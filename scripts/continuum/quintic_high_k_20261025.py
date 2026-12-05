"""Continue actual quintic chamber solutions with checkpoints and a memory guard.

Only a new output directory is written.  Original tables are read-only seeds.
The requested ladder uses increments of six so the singular branch sampling is
commensurate; every accepted Newton iterate is saved before proceeding.  The
package remains the sole implementation of cell geometry. This runner uses
residual-controlled damping and CG-only Newton linear solves.
These are numerical balanced solutions, not certified continuum approximations.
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
import scipy.sparse.linalg as spla
from chamber_ladder import Store

from posture.core.monomials import orbit_keys
from posture.solver.chamber import ChamberProblem, Level


def digest(path: Path) -> str:
    """Fingerprint a saved input or implementation source."""
    return hashlib.sha256(path.read_bytes()).hexdigest()


def atomic_json(path: Path, value: dict) -> None:
    """Save a complete record by atomic replacement."""
    tmp = path.with_suffix(path.suffix + ".tmp")
    tmp.write_text(json.dumps(value, indent=2) + "\n")
    os.replace(tmp, path)


def peak_gb() -> float:
    """Return legacy Linux ru_maxrss/1e6; records also carry true peak bytes."""
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6


def residual_solve(problem, initial, tol, maxiter, callback, stop_path, *, release_workspace=False):
    """Damped Newton with residual acceptance and CG only; never sparse LU.

    The production objective acceptance can accept a much worse mass residual
    near empty cells, and its CG fallback can cause excessive LU fill in three
    dimensions. This research runner retains the package geometry but replaces
    those two globalization/linear-algebra choices. It is not a convergence
    theorem. A failed linear solve raises damping rather than allocating LU.
    """
    theta = initial - initial.min()
    _, gradient, hessian, volume = problem.evaluate(theta)
    keep = np.ones(problem.M, dtype=bool)
    keep[int(np.argmax(problem.target))] = False
    floor = problem.target[keep] * problem.k / problem.chi
    mu = 0.0 if np.min(volume / problem.target) > 0.9 else 1.0
    mass_stop = max(tol, 2e-16 * problem.k**2)
    best = (float("inf"), theta, volume)
    history = []
    accepted_count = 0
    for iteration in range(maxiter):
        if stop_path.exists():
            raise InterruptedError(f"STOP file requested: {stop_path}")
        relative = (volume - problem.target) / problem.target
        maximum = float(np.max(np.abs(relative)))
        rms = float(np.sqrt(np.mean(relative**2)))
        if maximum < best[0]:
            best = (maximum, theta, volume)
        print(
            f"  safe it={iteration} max={maximum:.3e} rms={rms:.3e} "
            f"minmass={np.min(volume / problem.target):.4f} mu={mu:.2e}",
            flush=True,
        )
        if maximum <= mass_stop:
            break
        assert hessian is not None
        laplacian = (-hessian)[keep][:, keep].tocsr()
        diagonal = np.maximum(laplacian.diagonal(), floor)
        accepted = False
        for _ in range(15):
            matrix = laplacian + mu * sp.diags(diagonal) if mu > 0 else laplacian
            inverse_diagonal = 1 / np.maximum(matrix.diagonal(), np.finfo(float).tiny)
            preconditioner = spla.LinearOperator(
                matrix.shape, lambda x, inverse_diagonal=inverse_diagonal: inverse_diagonal * x
            )
            count = [0]

            def count_iteration(_, count=count):
                count[0] += 1

            delta = np.zeros(problem.M)
            delta[keep], info = spla.cg(
                matrix,
                gradient[keep],
                M=preconditioner,
                rtol=max(1e-12, min(1e-3, 0.05 * maximum)),
                atol=0.0,
                maxiter=12000,
                callback=count_iteration,
            )
            if info != 0 or not np.all(np.isfinite(delta)):
                print(f"    CG failed info={info}; increasing damping", flush=True)
                mu = max(10 * mu, 1e-5)
                continue
            if release_workspace:
                # The next expensive allocation is geometry, which does not use
                # the grounded linear system. Rebuild that cheap view only if
                # this trial is rejected; retain the original reference Hessian.
                del matrix, laplacian, preconditioner
            trial = theta + delta
            trial -= trial.min()
            _, trial_gradient, trial_hessian, trial_volume = problem.evaluate(trial)
            trial_relative = (trial_volume - problem.target) / problem.target
            trial_max = float(np.max(np.abs(trial_relative)))
            trial_rms = float(np.sqrt(np.mean(trial_relative**2)))
            accepted = (trial_rms < rms * (1 - 1e-4) and trial_max <= maximum * 1.02) or (
                trial_max < maximum * 0.9 and trial_rms <= rms * 1.02
            )
            history.append(
                dict(
                    iteration=iteration,
                    mu=mu,
                    cg_iterations=count[0],
                    max_before=maximum,
                    rms_before=rms,
                    max_after=trial_max,
                    rms_after=trial_rms,
                    accepted=bool(accepted),
                )
            )
            print(
                f"    trial max={trial_max:.3e} rms={trial_rms:.3e} "
                f"CG={count[0]} accepted={accepted}",
                flush=True,
            )
            if accepted:
                theta, gradient, hessian, volume = (
                    trial,
                    trial_gradient,
                    trial_hessian,
                    trial_volume,
                )
                callback(iteration, theta, trial_max)
                accepted_count += 1
                mu = 0.0 if np.min(volume / problem.target) > 0.9 else mu / 3
                if release_workspace:
                    del trial, trial_gradient, trial_hessian, trial_volume
                break
            if release_workspace:
                del trial, trial_gradient, trial_hessian, trial_volume
                laplacian = (-hessian)[keep][:, keep].tocsr()
            if maximum < 1e-8:
                break
            mu = max(10 * mu, 1e-5)
        if not accepted:
            if maximum >= 1e-8:
                raise RuntimeError("safe residual globalization stalled; checkpoint retained")
            break
    relative = (volume - problem.target) / problem.target
    final_max = float(np.max(np.abs(relative)))
    if final_max < best[0]:
        best = (final_max, theta, volume)
    problem.residual, theta, volume = best
    problem.theta = theta - theta.min()
    problem.volumes = volume * problem.r * problem.stab
    problem.iterations = accepted_count
    return history


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, default=Path("tables/n5"))
    parser.add_argument(
        "--out", type=Path, default=Path("tables/continuum/quintic_high_k_20261025")
    )
    parser.add_argument("--kmin", type=int, default=312)
    parser.add_argument("--kmax", type=int, default=600)
    parser.add_argument("--step", type=int, default=6)
    parser.add_argument("--max-gb", type=float, default=12.0)
    parser.add_argument("--tol", type=float, default=1e-11)
    parser.add_argument("--maxiter", type=int, default=40)
    parser.add_argument("--no-adjacent-seeds", action="store_true")
    parser.add_argument(
        "--predictor",
        choices=("baseline", "multilevel_log", "stable", "stable_multilevel_log"),
        default="baseline",
    )
    parser.add_argument("--release-workspace", action="store_true")
    parser.add_argument(
        "--job-path", type=Path, help="Separate status file for a supervised worker"
    )
    parser.add_argument("--stop-path", type=Path, help="Separate stop file for a supervised worker")
    args = parser.parse_args()
    args.out.mkdir(parents=True, exist_ok=True)
    job_path = args.job_path or args.out / "job.json"
    stop_path = args.stop_path or args.out / "STOP"
    job_path.parent.mkdir(parents=True, exist_ok=True)
    source = Store(5, str(args.source))
    store = Store(5, str(args.out))
    started = time.monotonic()
    source_levels = source.stored()
    milestones = list(range(args.kmin, args.kmax + 1, args.step))
    requested = []
    for k in milestones:
        if (
            not args.no_adjacent_seeds
            and not Path(store.path(k)).exists()
            and k - 1 not in requested
        ):
            requested.append(k - 1)
        requested.append(k)
    base_gb = peak_gb()
    marginal_gb_per_orbit = 0.0
    records = []
    geometry = {
        str(path): digest(path)
        for path in (Path("posture/core/cells.py"), Path("posture/solver/chamber.py"))
    }
    runner_hash = digest(Path(__file__))
    status = dict(
        n=5,
        pid=os.getpid(),
        requested_levels=requested,
        requested_milestones=milestones,
        requested_mass_tol=args.tol,
        max_gb=args.max_gb,
        source=str(args.source),
        output=str(args.out),
        geometry_sha256=geometry,
        runner_sha256=runner_hash,
        state="running",
        globalization="residual-controlled LM, Jacobi CG only, no LU fallback",
        predictor=args.predictor,
        release_linear_workspace=args.release_workspace,
        records=records,
    )
    atomic_json(job_path, status)
    print(json.dumps({k: v for k, v in status.items() if k != "geometry_sha256"}), flush=True)
    for k in requested:
        if stop_path.exists() or (args.out / "STOP").exists():
            status.update(state="stopped_by_file", elapsed_seconds=time.monotonic() - started)
            atomic_json(job_path, status)
            return
        if Path(store.path(k)).exists():
            if not Path(store.path(k, "json")).exists():
                raise RuntimeError(f"k={k}: partial CSV without metadata; preserved for review")
            rec = json.loads(Path(store.path(k, "json")).read_text())
            npz_path = args.out / f"k{k:04d}.npz"
            if not npz_path.exists():
                saved = store.load(k)
                temporary = npz_path.with_suffix(".tmp.npz")
                np.savez_compressed(temporary, kappa=saved.kappa, final_theta=saved.theta)
                os.replace(temporary, npz_path)
                atomic_json(
                    args.out / f"recovered_npz_k{k}.json",
                    dict(
                        k=k,
                        source_csv=str(store.path(k)),
                        source_sha256=digest(Path(store.path(k))),
                        recovered_npz_sha256=digest(npz_path),
                    ),
                )
            records.append(rec)
            marginal_gb_per_orbit = max(
                marginal_gb_per_orbit, max(0.0, rec["peak_gb"] - base_gb) / rec["M"]
            )
            continue
        number_orbits = len(orbit_keys(5, k))
        predicted = base_gb + 1.15 * marginal_gb_per_orbit * number_orbits
        if predicted > args.max_gb:
            status.update(
                state="stopped_before_memory_guard",
                next_k=k,
                predicted_peak_gb=predicted,
                elapsed_seconds=time.monotonic() - started,
            )
            atomic_json(job_path, status)
            print(f"memory guard before k={k}: predicted {predicted:.2f} GB", flush=True)
            return
        level_started = time.monotonic()
        problem = ChamberProblem(5, k)
        checkpoint = Path(store.ckpt(k))
        chosen = sorted(set(source_levels + store.stored()))
        seed_degrees = [kk for kk in chosen if kk < k][-2:]
        seed_inputs = []
        predictor_metadata = {"method": args.predictor}
        if checkpoint.exists():
            with np.load(checkpoint) as data:
                saved_err = float(data["err"])
            if np.isfinite(saved_err) and saved_err > 1.1:
                archived = checkpoint.with_name(f"k{k}_abandoned_residual_{saved_err:.3f}.npz")
                os.replace(checkpoint, archived)
                print(f"preserved divergent checkpoint as {archived}", flush=True)
        if checkpoint.exists():
            with np.load(checkpoint) as data:
                initial = data["theta"]
            origin = "checkpoint"
            predictor_metadata = {"method": "checkpoint"}
        else:
            levels = []
            for kk in seed_degrees:
                seed_store = store if Path(store.path(kk)).exists() else source
                path = Path(seed_store.out) / f"k{kk:04d}.npz"
                if path.exists():
                    with np.load(path) as data:
                        levels.append(Level(5, kk, data["kappa"], data["final_theta"]))
                else:
                    levels.append(seed_store.load(kk))
                    path = Path(seed_store.path(kk))
                seed_inputs.append(dict(k=kk, path=str(path), sha256=digest(path)))
            print(f"k={k} M={problem.M}: warm interpolation from {seed_degrees}", flush=True)
            if args.predictor == "baseline":
                initial = problem.warm_start(levels)
            else:
                from quintic_rate_predictor_20261027 import predict

                initial, predictor_metadata = predict(problem, levels, args.predictor)
                predictor_metadata["implementation_sha256"] = digest(
                    Path(__file__).with_name("quintic_rate_predictor_20261027.py")
                )
            del levels
            origin = "+".join(map(str, seed_degrees))
        setup_seconds = time.monotonic() - level_started

        def save_checkpoint(
            it: int, theta: np.ndarray, err: float, checkpoint=checkpoint, k=k
        ) -> None:
            tmp = checkpoint.with_suffix(".tmp.npz")
            np.savez(tmp, theta=theta, it=it, err=err)
            os.replace(tmp, checkpoint)
            status.update(
                current_k=k,
                last_accepted_iteration=it,
                last_accepted_relative_residual=err if np.isfinite(err) else None,
                elapsed_seconds=time.monotonic() - started,
                peak_gb=peak_gb(),
            )
            atomic_json(job_path, status)
            print(f"checkpoint k={k} it={it} res={err:.3e} peak={peak_gb():.2f} GB", flush=True)

        save_checkpoint(-1, initial, float("inf"))
        try:
            history = residual_solve(
                problem,
                initial,
                args.tol,
                args.maxiter,
                save_checkpoint,
                stop_path,
                release_workspace=args.release_workspace,
            )
        except BaseException as exc:
            status.update(
                state="stopped_by_file" if isinstance(exc, InterruptedError) else "failed",
                failure_type=type(exc).__name__,
                failure_message=str(exc),
                elapsed_seconds=time.monotonic() - started,
            )
            atomic_json(job_path, status)
            raise
        save_checkpoint(problem.iterations, problem.theta, problem.residual)
        if problem.residual > 1e-8:
            raise RuntimeError(
                f"k={k}: unaccepted residual {problem.residual:.3e}; checkpoint kept"
            )
        rec = dict(
            n=5,
            k=k,
            M=int(problem.M),
            N=int(problem.N),
            residual=float(problem.residual),
            requested_mass_tol=args.tol,
            effective_production_mass_tol=max(args.tol, 2e-16 * k**2),
            iterations=problem.iterations,
            evaluations=problem.evaluations,
            seconds=time.monotonic() - level_started,
            seconds_setup=setup_seconds,
            peak_gb=peak_gb(),
            peak_rss_bytes=resource.getrusage(resource.RUSAGE_SELF).ru_maxrss * 1024,
            supervised_job_path=str(job_path) if args.job_path else None,
            solver="chamber_geometry_residual_controlled_CG_only",
            globalization_history=history,
            warm_start=origin,
            predictor_metadata=predictor_metadata,
            release_linear_workspace=args.release_workspace,
            seed_inputs=seed_inputs,
            geometry_sha256=geometry,
            runner_sha256=runner_hash,
        )
        store.write(problem, rec)
        npz = args.out / f"k{k:04d}.npz"
        tmp = npz.with_suffix(".tmp.npz")
        np.savez_compressed(tmp, kappa=problem.kappa, final_theta=problem.theta)
        os.replace(tmp, npz)
        records.append(rec)
        marginal_gb_per_orbit = max(
            marginal_gb_per_orbit, max(0.0, peak_gb() - base_gb) / problem.M
        )
        status.update(
            last_completed_k=k, elapsed_seconds=time.monotonic() - started, records=records
        )
        atomic_json(job_path, status)
        print(json.dumps(rec), flush=True)
        del problem, initial
    status.update(state="complete", elapsed_seconds=time.monotonic() - started)
    atomic_json(job_path, status)


if __name__ == "__main__":
    main()
