"""Audit and polish saved chamber solutions without changing the original tables.

This research script bypasses the production solver's deliberate residual floor.
Geometry still comes exclusively from ``ChamberProblem.evaluate``.  Newton steps
are accepted by their recomputed relative mass residual, not by an objective
difference too small to resolve in float64.  A smaller residual is numerical
evidence; it is not a certified potential error bound.

    uv run python scripts/continuum/polish_rates.py --n 4 --levels 192
    uv run python scripts/continuum/polish_rates.py --n 4 --levels 768,1800
    uv run python scripts/continuum/polish_rates.py --n 5 --levels 96,300

Each result is written to a separate output directory, including an NPZ audit of
the initial weights and the proposed Newton corrections. Existing result files
are skipped unless ``--replace`` is explicitly supplied.
"""

from __future__ import annotations

import argparse
import csv
import hashlib
import json
import os
import resource
import time
from pathlib import Path

import numpy as np
from chamber_ladder import Store

from posture.solver.chamber import ChamberProblem, _solve_spd


def residuals(volume: np.ndarray, target: np.ndarray) -> tuple[float, float]:
    """Return maximum and RMS relative cell-mass residuals."""
    relative = (volume - target) / target
    return float(np.max(np.abs(relative))), float(np.sqrt(np.mean(relative**2)))


def sha256(path: Path) -> str:
    """Fingerprint an input or geometry source for reproducibility."""
    digest = hashlib.sha256()
    with path.open("rb") as handle:
        for block in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(block)
    return digest.hexdigest()


def write_result(
    out: Path,
    problem: ChamberProblem,
    initial: np.ndarray,
    proposals: list[np.ndarray],
    record: dict,
) -> None:
    """Write only research outputs, using atomic replacement for each artifact."""
    out.mkdir(parents=True, exist_ok=True)
    stem = out / f"k{problem.k:04d}"
    csv_path = stem.with_suffix(".csv")
    tmp = csv_path.with_suffix(".csv.tmp")
    with tmp.open("w", newline="") as handle:
        writer = csv.writer(handle)
        writer.writerow(["n", "k", *[f"a{i}" for i in range(1, problem.n + 1)], "f"])
        for alpha, value in zip(problem.kappa[:, ::-1], problem.theta, strict=True):
            writer.writerow([problem.n, problem.k, *alpha.tolist(), repr(float(value))])
    os.replace(tmp, csv_path)
    audit_path = stem.with_suffix(".npz")
    audit_tmp = stem.with_suffix(".tmp.npz")
    np.savez_compressed(
        audit_tmp,
        kappa=problem.kappa,
        initial_theta=initial,
        final_theta=problem.theta,
        proposed_delta=np.asarray(proposals),
    )
    os.replace(audit_tmp, audit_path)
    json_path = stem.with_suffix(".json")
    json_tmp = json_path.with_suffix(".json.tmp")
    json_tmp.write_text(json.dumps(record, indent=2) + "\n")
    os.replace(json_tmp, json_path)


def polish(args: argparse.Namespace, k: int) -> None:
    """Refine a saved level with residual-controlled grounded Newton steps."""
    out = Path(args.out or f"tables/continuum/refined/n{args.n}")
    if (out / f"k{k:04d}.json").exists() and not args.replace:
        print(f"n={args.n} k={k}: research result exists, skipped", flush=True)
        return
    source = Store(args.n, args.source or f"tables/n{args.n}")
    t0 = time.monotonic()
    level = source.load(k)
    problem = ChamberProblem(args.n, k)
    initial = level.theta.copy()
    theta = initial.copy()
    _, gradient, hessian, volume = problem.evaluate(theta)
    initial_max, initial_rms = residuals(volume, problem.target)
    current_max, current_rms = initial_max, initial_rms
    keep = np.ones(problem.M, dtype=bool)
    anchor = int(np.argmax(problem.target))
    keep[anchor] = False
    factorization = None
    history = []
    proposals = []
    print(
        f"n={args.n} k={k} M={problem.M}: initial max={initial_max:.6e} rms={initial_rms:.6e}",
        flush=True,
    )
    for iteration in range(args.maxiter):
        if args.tol > 0 and current_max <= args.tol:
            break
        assert hessian is not None
        laplacian = (-hessian)[keep][:, keep].tocsc()
        delta = np.zeros(problem.M)
        delta[keep], factorization = _solve_spd(
            laplacian, gradient[keep], factorization, problem.d, args.linear_tol
        )
        if not np.all(np.isfinite(delta)):
            raise RuntimeError("nonfinite Newton correction")
        # Vertex-gauged corrections are the quantities entering rate diagnostics.
        vertex = int(np.argmax(problem.kappa[:, 0]))
        scaled_delta = (delta - delta[vertex]) / k
        proposals.append(delta.copy())
        proposal = dict(
            iteration=iteration,
            max_before=current_max,
            rms_before=current_rms,
            normalized_correction_sup=float(np.max(np.abs(scaled_delta))),
            k2_normalized_correction_sup=float(k * k * np.max(np.abs(scaled_delta))),
            linear_relative_residual=float(
                np.linalg.norm(laplacian @ delta[keep] - gradient[keep])
                / max(np.linalg.norm(gradient[keep]), np.finfo(float).tiny)
            ),
            trials=[],
            accepted=False,
        )
        for fraction in args.steps:
            trial = theta + fraction * delta
            trial -= trial.min()
            if np.array_equal(trial, theta):
                proposal["trials"].append(dict(fraction=fraction, unchanged=True))
                continue
            _, trial_gradient, trial_hessian, trial_volume = problem.evaluate(trial)
            trial_max, trial_rms = residuals(trial_volume, problem.target)
            proposal["trials"].append(dict(fraction=fraction, residual=trial_max, rms=trial_rms))
            # Maximum residual is the recorded contract. RMS alone cannot accept
            # an iterate with a worse worst cell.
            if trial_max < current_max * (1.0 - args.min_gain):
                theta, gradient, hessian, volume = (
                    trial,
                    trial_gradient,
                    trial_hessian,
                    trial_volume,
                )
                current_max, current_rms = trial_max, trial_rms
                proposal["accepted"] = True
                proposal["fraction"] = fraction
                break
        history.append(proposal)
        print(
            f"  it={iteration} max={current_max:.6e} rms={current_rms:.6e} "
            f"k2*dF={proposal['k2_normalized_correction_sup']:.3e} "
            f"accepted={proposal['accepted']}",
            flush=True,
        )
        if not proposal["accepted"] or (
            proposal["k2_normalized_correction_sup"] < args.scaled_stop
        ):
            break
    problem.theta = theta - theta.min()
    problem.residual = current_max
    vertex = int(np.argmax(problem.kappa[:, 0]))
    difference = ((problem.theta - problem.theta[vertex]) - (initial - initial[vertex])) / k
    record = dict(
        n=args.n,
        k=k,
        N=problem.N,
        M=problem.M,
        solver="research_residual_polish",
        geometry="ChamberProblem.evaluate (unchanged package geometry)",
        source=str(Path(source.path(k)).resolve()),
        source_sha256=sha256(Path(source.path(k))),
        geometry_sha256={
            str(path): sha256(path)
            for path in (Path("posture/core/cells.py"), Path("posture/solver/chamber.py"))
        },
        original_record=(
            json.loads(Path(source.path(k, "json")).read_text())
            if Path(source.path(k, "json")).exists()
            else None
        ),
        initial_residual=initial_max,
        residual=current_max,
        initial_rms=initial_rms,
        rms=current_rms,
        normalized_change_sup=float(np.max(np.abs(difference))),
        k2_normalized_change_sup=float(k * k * np.max(np.abs(difference))),
        seconds=time.monotonic() - t0,
        peak_gb=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6,
        linear_tol=args.linear_tol,
        requested_mass_tol=args.tol,
        maxiter=args.maxiter,
        trial_steps=args.steps,
        scaled_stop=args.scaled_stop,
        history=history,
    )
    write_result(out, problem, initial, proposals, record)
    print(
        f"  saved {out}/k{k:04d}.*; max {initial_max:.3e}->{current_max:.3e}, "
        f"change*k²={record['k2_normalized_change_sup']:.3e}, "
        f"{record['seconds']:.1f}s peak={record['peak_gb']:.2f}GB",
        flush=True,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, required=True, choices=(4, 5))
    parser.add_argument("--levels", required=True, help="comma-separated stored levels")
    parser.add_argument("--source", help="original table directory, read only")
    parser.add_argument("--out", help="separate research output directory")
    parser.add_argument("--maxiter", type=int, default=4)
    parser.add_argument("--tol", type=float, default=0.0)
    parser.add_argument("--linear-tol", type=float, default=1e-13)
    parser.add_argument("--min-gain", type=float, default=1e-3)
    parser.add_argument(
        "--scaled-stop",
        type=float,
        default=1e-8,
        help="stop after recording a Newton correction smaller than this in k² F units",
    )
    parser.add_argument("--steps", default="1,0.5,0.25")
    parser.add_argument("--replace", action="store_true")
    args = parser.parse_args()
    args.steps = [float(value) for value in args.steps.split(",")]
    for k in sorted({int(value) for value in args.levels.split(",")}):
        polish(args, k)


if __name__ == "__main__":
    main()
