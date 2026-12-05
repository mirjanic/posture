"""Compute a requested sparse degree from a saved coarse chamber solution.

This runner preserves the original tables and writes an atomic checkpoint after
every accepted Newton step. Geometry and warm interpolation use the package.
"""

from __future__ import annotations

import argparse
import hashlib
import json
import os
import resource
import time
from pathlib import Path

import numpy as np
import scipy.sparse as sp
from chamber_ladder import Store

from posture.solver.chamber import ChamberProblem, Level, _solve_spd


def sha256(path: Path) -> str:
    """Fingerprint a numerical input or implementation source."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def solve_residual(problem, initial, tol, maxiter, callback):
    """Globalize Newton by relative cell residuals, retaining package geometry.

    Empty cells receive stronger initial Levenberg damping than a nearly
    balanced warm start needs. A step must improve either the relative RMS or
    maximum residual without substantially worsening the other. This is a
    research acceptance heuristic, not a global convergence theorem.
    Once all cells contain over
    90 percent of their target, the undamped Newton equation is used.
    """
    theta = initial - initial.min()
    _, gradient, hessian, volume = problem.evaluate(theta)
    keep = np.ones(problem.M, dtype=bool)
    keep[int(np.argmax(problem.target))] = False
    floor = problem.target[keep] * problem.k / problem.chi
    mu = 0.0 if np.min(volume / problem.target) > 0.9 else 1.0
    mass_stop = max(tol, 2e-16 * problem.k**2)
    history = []
    best = (float("inf"), theta, volume)
    accepted_count = 0
    for iteration in range(maxiter):
        relative = (volume - problem.target) / problem.target
        maximum = float(np.max(np.abs(relative)))
        rms = float(np.sqrt(np.mean(relative**2)))
        if maximum < best[0]:
            best = (maximum, theta, volume)
        print(
            f"    it {iteration:3d} rel.res={maximum:.3e} rms={rms:.3e} "
            f"min vol/target={np.min(volume / problem.target):.3f} mu={mu:.3e}",
            flush=True,
        )
        if maximum <= mass_stop:
            break
        assert hessian is not None
        laplacian = (-hessian)[keep][:, keep].tocsc()
        diagonal = np.maximum(laplacian.diagonal(), floor)
        accepted = False
        for _ in range(12):
            matrix = laplacian + mu * sp.diags(diagonal) if mu > 0 else laplacian
            delta = np.zeros(problem.M)
            delta[keep], _ = _solve_spd(
                matrix.tocsc(),
                gradient[keep],
                None,
                problem.d,
                max(1e-12, min(1e-2, 0.1 * maximum)),
            )
            if not np.all(np.isfinite(delta)):
                mu = max(10 * mu, 1e-6)
                continue
            trial = theta + delta
            trial -= trial.min()
            _, trial_gradient, trial_hessian, trial_volume = problem.evaluate(trial)
            trial_relative = (trial_volume - problem.target) / problem.target
            trial_max = float(np.max(np.abs(trial_relative)))
            trial_rms = float(np.sqrt(np.mean(trial_relative**2)))
            accepted = (trial_rms < rms * (1 - 1e-4) and trial_max <= maximum * 1.05) or (
                trial_max < maximum * 0.9 and trial_rms <= rms * 1.05
            )
            history.append(
                dict(
                    iteration=iteration,
                    mu=mu,
                    max_before=maximum,
                    rms_before=rms,
                    max_after=trial_max,
                    rms_after=trial_rms,
                    accepted=bool(accepted),
                )
            )
            print(
                f"      trial mu={mu:.3e}: max={trial_max:.3e} "
                f"rms={trial_rms:.3e} accepted={accepted}",
                flush=True,
            )
            if accepted:
                theta, gradient, hessian, volume = (
                    trial,
                    trial_gradient,
                    trial_hessian,
                    trial_volume,
                )
                if trial_max < best[0]:
                    best = (trial_max, theta, volume)
                callback(iteration, theta, trial_max)
                accepted_count += 1
                mu = 0.0 if np.min(volume / problem.target) > 0.9 else mu / 3
                break
            if maximum < 1e-8:
                break  # Leave roundoff-limited refinements to the separate polish.
            mu = max(10 * mu, 1e-6)
        if not accepted:
            if maximum >= 1e-8:
                raise RuntimeError("residual globalization stalled; checkpoint retained")
            break
    problem.residual, theta, volume = best
    problem.theta = theta - theta.min()
    problem.volumes = volume * problem.r * problem.stab
    problem.iterations = accepted_count
    return history


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, required=True, choices=(4, 5))
    parser.add_argument("--k", type=int, required=True)
    parser.add_argument("--seed", type=int, required=True)
    parser.add_argument("--extra-seed", type=int, help="average a second saved interpolant")
    parser.add_argument("--source")
    parser.add_argument("--out")
    parser.add_argument("--maxiter", type=int, default=60)
    parser.add_argument("--tol", type=float, default=1e-11)
    parser.add_argument("--residual-globalization", action="store_true")
    args = parser.parse_args()
    seed_degrees = [args.seed]
    if args.extra_seed is not None:
        seed_degrees.append(args.extra_seed)
    if len(set(seed_degrees)) != len(seed_degrees) or any(
        not 0 < degree < args.k for degree in seed_degrees
    ):
        raise ValueError("seeds must be distinct positive degrees below the target")
    source = Path(args.source or f"tables/continuum/refined/n{args.n}")
    out = Path(args.out or f"tables/continuum/extension/n{args.n}")
    store = Store(args.n, str(out))
    if Path(store.path(args.k)).exists() and Path(store.path(args.k, "json")).exists():
        print(f"n={args.n} k={args.k}: saved result exists, skipped", flush=True)
        return
    started = time.monotonic()
    problem = ChamberProblem(args.n, args.k)
    checkpoint = Path(store.ckpt(args.k))
    seed_path = source / f"k{args.seed:04d}.npz"
    seed_paths = [source / f"k{degree:04d}.npz" for degree in seed_degrees]
    checkpoint_origin = None
    origin = "saved coarse interpolation"
    if checkpoint.exists():
        checkpoint_origin = dict(path=str(checkpoint), sha256=sha256(checkpoint))
        with np.load(checkpoint) as data:
            initial = data["theta"]
            if len(initial) != problem.M:
                raise ValueError("checkpoint size does not match target degree")
            origin = f"checkpoint iteration {int(data['it'])}"
    else:
        levels = []
        for degree, path in zip(seed_degrees, seed_paths, strict=True):
            with np.load(path) as data:
                levels.append(Level(args.n, degree, data["kappa"], data["final_theta"]))
        print(
            f"n={args.n} k={args.k}: {problem.M} orbits, interpolate saved {seed_degrees}",
            flush=True,
        )
        initial = problem.warm_start(levels)
        del levels
    warm_seconds = time.monotonic() - started

    def save_checkpoint(iteration: int, theta: np.ndarray, err: float) -> None:
        tmp = checkpoint.with_suffix(".tmp.npz")
        np.savez(tmp, theta=theta, it=iteration, err=err)
        os.replace(tmp, checkpoint)
        print(
            f"  checkpoint {iteration}: residual={err:.6e}, "
            f"elapsed={time.monotonic() - started:.1f}s, "
            f"peak={resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6:.2f}GB",
            flush=True,
        )

    save_checkpoint(-1, initial, float("inf"))
    print(f"  start from {origin}; setup {warm_seconds:.1f}s", flush=True)
    if args.residual_globalization:
        history = solve_residual(problem, initial, args.tol, args.maxiter, save_checkpoint)
    else:
        history = None
        problem.solve(
            tol=args.tol,
            maxit=args.maxiter,
            verbose=True,
            theta0=initial,
            callback=save_checkpoint,
        )
    save_checkpoint(problem.iterations, problem.theta, problem.residual)
    if problem.residual > 1e-7:
        raise RuntimeError(f"not converged: {problem.residual:.3e}; checkpoint retained")
    record = dict(
        n=args.n,
        k=args.k,
        N=problem.N,
        M=problem.M,
        residual=float(problem.residual),
        iterations=problem.iterations,
        evaluations=problem.evaluations,
        seconds=time.monotonic() - started,
        seconds_warm_start=warm_seconds,
        peak_gb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6,
        solver=(
            "chamber_sparse_extension_residual_globalization"
            if args.residual_globalization
            else "chamber_sparse_extension"
        ),
        globalization_history=history,
        seed_degree=args.seed,
        seed_path=str(seed_path),
        seed_sha256=sha256(seed_path),
        seed_inputs=[dict(path=str(path), sha256=sha256(path)) for path in seed_paths],
        checkpoint_origin=checkpoint_origin,
        warm_start=origin,
        requested_mass_tol=args.tol,
        production_mass_floor=2e-16 * args.k**2,
        geometry_sha256={
            str(path): sha256(path)
            for path in (Path("posture/core/cells.py"), Path("posture/solver/chamber.py"))
        },
    )
    store.write(problem, record)
    print(json.dumps(record, indent=2), flush=True)


if __name__ == "__main__":
    main()
