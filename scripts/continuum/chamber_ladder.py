"""Every level k of the equal-volume problem at n = 4 or 5, from the chamber solver.

The chamber problem (`posture.solver.chamber`) has one site per S_n orbit and solves
a level in a few warm-started Newton steps, so the whole ladder k = kmin..kmax is
affordable well past what single levels used to cost.  Each level k is warm-started
from the two stored levels just below it (normally k-1 and k-2; see
`ChamberProblem.warm_start`), solved, and written atomically in
the per-orbit format -- one row per orbit, its sorted
representative and f -- with a json record of residual, iterations, time and memory.

RESUMING.  A level already on disk is skipped.  Within a level the weights are
checkpointed after every accepted Newton step (<out>/ckpt/k*.npz), and a restarted
chain resumes the level from its checkpoint.  A chain whose first level has no
stored level below it seeds itself by a halving ladder (`solve_chamber`), so
several chains can run side by side on disjoint ranges of k, sharing <out>.

BLOCKS.  With --block B, workers claim the blocks [kmin + jB, kmin + (j+1)B) in
increasing order (an O_EXCL pid file in <out>/claims; a dead worker's claim is
taken over), so any number of workers can be started or killed at any time; each
seeds its block by a halving ladder unless the two levels below are stored.

MEMORY.  The peak RSS per orbit of the levels done so far predicts the next level's
peak; a chain stops cleanly before a level predicted to exceed --max-gb.

    python scripts/continuum/chamber_ladder.py --n 4 --kmin 2 --kmax 1500
    python scripts/continuum/chamber_ladder.py --n 5 --kmin 61 --kmax 400 --block 40 --max-gb 4
"""

from __future__ import annotations

import argparse
import csv
import glob
import json
import logging
import os
import re
import resource
import sys
import time

import numpy as np

from posture.core.monomials import orbit_keys
from posture.solver.chamber import ChamberProblem, Level, solve_chamber
from posture.solver.split import SplitProblem

logging.basicConfig(level=logging.WARNING, format="%(asctime)s %(name)s %(message)s")


def peak_gb() -> float:
    return resource.getrusage(resource.RUSAGE_SELF).ru_maxrss / 1e6


def rss_gb() -> float:
    with open("/proc/self/statm") as fh:
        return int(fh.read().split()[1]) * os.sysconf("SC_PAGE_SIZE") / 1e9


class Store:
    """Levels of one n on disk: <out>/k<k>.csv (per orbit or per site) + .json."""

    def __init__(self, n: int, out: str) -> None:
        self.n, self.out = n, out
        self.width = 3 if n >= 5 else 4
        os.makedirs(os.path.join(out, "ckpt"), exist_ok=True)

    def path(self, k: int, ext: str = "csv") -> str:
        return os.path.join(self.out, f"k{k:0{self.width}d}.{ext}")

    def ckpt(self, k: int) -> str:
        return os.path.join(self.out, "ckpt", f"k{k}.npz")

    def stored(self) -> list[int]:
        ks = []
        for p in glob.glob(os.path.join(self.out, "k*.csv")):
            m = re.fullmatch(r"k(\d+)\.csv", os.path.basename(p))
            if m:
                ks.append(int(m.group(1)))
        return sorted(ks)

    def load(self, k: int) -> Level:
        """theta by orbit; rows may be one per orbit or one per site (any order)."""
        n = self.n
        kappa = orbit_keys(n, k)
        base = k + 1
        code = np.zeros(len(kappa), dtype=np.int64)
        for c in range(n):
            code = code * base + kappa[:, c]
        order = np.argsort(code)
        a, fv = [], []
        with open(self.path(k)) as fh:
            for r in csv.DictReader(fh):
                a.append([int(r[f"a{i}"]) for i in range(1, n + 1)])
                fv.append(float(r["f"]))
        A = -np.sort(-np.array(a, dtype=np.int64), axis=1)  # descending: the orbit key
        rc = np.zeros(len(A), dtype=np.int64)
        for c in range(n):
            rc = rc * base + A[:, c]
        pos = order[np.searchsorted(code[order], rc)]
        if not np.array_equal(code[pos], rc):
            raise ValueError(f"{self.path(k)}: a row is not an orbit of level {k}")
        theta = np.full(len(kappa), np.nan)
        theta[pos] = fv
        if np.isnan(theta).any():
            raise ValueError(f"{self.path(k)}: {int(np.isnan(theta).sum())} orbits missing")
        return Level(n, k, kappa, theta - theta.min())

    def write(self, P: ChamberProblem, rec: dict) -> None:
        tmp = self.path(P.k) + ".tmp"
        alpha_sorted = P.kappa[:, ::-1]  # ascending, as in the n5 tables
        with open(tmp, "w", newline="") as fh:
            w = csv.writer(fh)
            w.writerow(["n", "k"] + [f"a{i}" for i in range(1, self.n + 1)] + ["f"])
            for row, val in zip(alpha_sorted.tolist(), P.theta.tolist(), strict=True):
                w.writerow([self.n, P.k, *row, repr(val)])
        os.replace(tmp, self.path(P.k))
        tmpj = self.path(P.k, "json") + ".tmp"
        with open(tmpj, "w") as fh:
            json.dump(rec, fh)
        os.replace(tmpj, self.path(P.k, "json"))
        if os.path.exists(self.ckpt(P.k)):
            os.remove(self.ckpt(P.k))


def solve_level(store: Store, k: int, tol: float, log) -> tuple[ChamberProblem, dict]:
    n = store.n
    t0 = time.time()
    if k < 12:  # tiny levels: the split problem starts cold, the chamber cannot
        S = SplitProblem(n, k).solve(tol=tol)
        P = ChamberProblem(n, k)
        P.solve(tol=tol, theta0=S.theta)
        return P, dict(source="split", warm_res=float("nan"), seconds_ws=0.0)
    P = ChamberProblem(n, k)
    below = [kk for kk in store.stored() if k - 4 <= kk < k][-2:]
    source = "ladder"
    theta0 = None
    if os.path.exists(store.ckpt(k)):
        z = np.load(store.ckpt(k))
        if len(z["theta"]) == P.M:
            theta0, source = z["theta"], f"checkpoint(it {int(z['it'])})"
    if theta0 is None and below:
        prevs = [store.load(kk) for kk in below]
        theta0 = P.warm_start(prevs)
        source = "+".join(str(kk) for kk in below)
    if theta0 is None:
        log(f"k={k}: no stored level near below ({below}), seeding by a halving ladder")
        theta0 = solve_chamber(n, k, tol=1e-6).theta
    tws = time.time() - t0

    def ckpt(it, th, err):
        tmp = store.ckpt(k) + ".tmp.npz"
        np.savez(tmp, theta=th, it=it, err=err)
        os.replace(tmp, store.ckpt(k))

    _, _, _, v = P.evaluate(theta0, want_hess=False)
    warm_res = float(np.max(np.abs(v - P.target) / P.target))
    P.evaluations = 0
    P.solve(tol=tol, theta0=theta0, callback=ckpt)
    return P, dict(source=source, warm_res=warm_res, seconds_ws=tws)


def claim_block(store: Store, kmin: int, kmax: int, size: int) -> int | None:
    """The lowest block start b (kmin + j size) not finished and not held by a live
    worker, claimed atomically by a pid file; None when nothing is left.
    """
    cdir = os.path.join(store.out, "claims")
    os.makedirs(cdir, exist_ok=True)
    done = set(store.stored())
    for b in range(kmin, kmax + 1, size):
        if all(k in done for k in range(b, min(b + size, kmax + 1))):
            continue
        path = os.path.join(cdir, f"b{b}")
        for _ in range(2):
            try:
                fd = os.open(path, os.O_CREAT | os.O_EXCL | os.O_WRONLY)
            except FileExistsError:
                try:
                    pid = int(open(path).read().strip() or 0)
                    os.kill(pid, 0)  # alive: held
                    break
                except (ValueError, ProcessLookupError, FileNotFoundError):
                    try:
                        os.remove(path)  # stale: its worker died
                    except FileNotFoundError:
                        pass
                    continue
            os.write(fd, str(os.getpid()).encode())
            os.close(fd)
            return b
    return None


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--kmin", type=int, required=True)
    ap.add_argument("--kmax", type=int, required=True)
    ap.add_argument("--block", type=int, default=0, help="claim blocks of this many levels")
    ap.add_argument("--out", default=None)
    ap.add_argument("--tol", type=float, default=1e-11)
    ap.add_argument("--max-gb", type=float, default=6.0)
    args = ap.parse_args()
    out = args.out or os.path.join("tables", f"n{args.n}")
    store = Store(args.n, out)
    tag = f"[n={args.n} pid {os.getpid()}]"

    def log(msg: str) -> None:
        print(f"{time.strftime('%H:%M:%S')} {tag} {msg}", flush=True)

    log(
        f"start {args.kmin}..{args.kmax} block {args.block}, out={out}, stored {len(store.stored())}"
    )
    base_gb = rss_gb()  # interpreter and libraries
    gb_per_orbit = 0.0  # marginal peak memory per orbit, from levels with M >= 2000
    while True:
        if args.block > 0:
            b = claim_block(store, args.kmin, args.kmax, args.block)
            if b is None:
                break
            ks = range(b, min(b + args.block, args.kmax + 1))
            log(f"claimed block {b}..{ks[-1]}")
        else:
            ks = range(args.kmin, args.kmax + 1)
        for k in ks:
            if os.path.exists(store.path(k)):
                continue
            M = len(orbit_keys(args.n, k))
            pred = base_gb + gb_per_orbit * M * 1.15
            if pred > args.max_gb:
                log(f"k={k}: predicted peak {pred:.1f} GB > {args.max_gb} GB, stopping")
                return
            t0 = time.time()
            P, info = solve_level(store, k, args.tol, log)
            sec = time.time() - t0
            if P.residual > 1e-7:
                log(f"k={k}: NOT converged (residual {P.residual:.1e}), not stored; stopping")
                sys.exit(1)
            rec = dict(
                n=args.n,
                k=k,
                N=int(P.N),
                M=int(P.M),
                residual=float(P.residual),
                iterations=int(P.iterations),
                evaluations=int(P.evaluations),
                warm_residual=info["warm_res"],
                warm_start=info["source"],
                seconds=sec,
                seconds_warm_start=info["seconds_ws"],
                peak_gb=peak_gb(),
                solver="chamber",
            )
            store.write(P, rec)
            if P.M >= 2000:
                gb_per_orbit = max(gb_per_orbit, (peak_gb() - base_gb) / P.M)
            log(
                f"k={k} M={P.M} from {info['source']}: warm res {info['warm_res']:.1e} -> "
                f"{P.residual:.1e} in {P.iterations} it/{P.evaluations} ev, {sec:.1f}s, "
                f"peak {peak_gb():.2f} GB"
            )
        if args.block <= 0:
            break
    log("done")


if __name__ == "__main__":
    main()
