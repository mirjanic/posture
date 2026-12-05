#!/usr/bin/env python3
"""Compute the decay exponents of the balanced metric at the LCS limit (allowed diagonal).

    posture --n 3 --k 10                  one level, print the orbit table
    posture --n 3 --kmax 10             sweep k = 2..10 (warm-started)
    posture --n 4 --k 2 --out tables    also write exponents_n{n}.csv
    posture --n 3 --k 10 --certify      exact rational certification (n = 3)
    posture --n 4 --k 200 --split       facet-split solver (fast; same weights)

The exponents f(alpha) are the solution of the equal-volume Laguerre problem
on the essential skeleton; see posture/solver/laguerre.py for the derivation.
For cubic curves (n = 3) the answer is rational and --certify recomputes every
cell in exact Fraction arithmetic, checking the equal-volume condition to
zero and the solution against the floor law floor((a_i - a_j)^2/4)/k.

The CSV has one row per allowed monomial: k, alpha, orbit, multiplicity,
f, F = f/k, cell_volume (which equals Vol(B)/N at the solution, so its
spread is the per-orbit residual), and for n = 3 the exact reference values.
"""

from __future__ import annotations

import argparse
import csv
import os
import time
from fractions import Fraction

import numpy as np

from .reference import torus_continuum, torus_floor_law
from .solver.laguerre import LaguerreProblem
from .solver.split import SplitProblem, solve_split


def solve_levels(
    n: int,
    kmin: int,
    kmax: int,
    chi: float = 2.0,
    backend: str = "auto",
    tol: float = 1e-10,
    verbose: bool = True,
    split: bool = False,
) -> list[LaguerreProblem] | list[SplitProblem]:
    """Solve the equal-volume problem for each k in [kmin, kmax].

    With `split` the facet-split solver (`posture.solver.split`) is used: the same
    weights, from one flat problem on one facet, warm-started level to level.
    """
    problems, warm = [], None
    for k in range(kmin, kmax + 1):
        t0 = time.time()
        if split and isinstance(warm, SplitProblem):
            P = SplitProblem(n, k, chi=chi, backend=backend)
            P.solve(tol=tol, theta0=P.warm_start(warm))
        elif split:
            P = solve_split(n, k, chi=chi, tol=tol)  # halving ladder up to k
        else:
            P = LaguerreProblem(n, k, chi=chi, backend=backend)
            P.solve(
                tol=tol, theta0=_warm_start(P, warm if isinstance(warm, LaguerreProblem) else None)
            )
        warm = P
        problems.append(P)
        if verbose:
            print(
                f"  n={n} k={k:2d}  sites={P.N:4d}  orbits={P.M:3d}  "
                f"residual={P.residual:.1e}  {time.time() - t0:6.1f}s"
            )
    return problems


def _warm_start(P: LaguerreProblem, prev: LaguerreProblem | None) -> np.ndarray | None:
    """Interpolate the previous level's F = f/k onto the new sites.

    F is k-independent to leading order, so this is a good initial guess and
    cuts the iteration count roughly in half.
    """
    if prev is None:
        return None
    xi_new = P.sites[P.reps] / P.k
    xi_old = prev.sites / prev.k
    th = np.zeros(P.M)
    for r, x in enumerate(xi_new):
        d = ((xi_old - x) ** 2).sum(1)
        th[r] = P.k * prev.f[int(np.argmin(d))] / prev.k
    return th - th.min()


def write_exponents(problems: list[LaguerreProblem] | list[SplitProblem], n: int, out: str) -> str:
    """One CSV row per allowed monomial; see module docstring for columns."""
    os.makedirs(out, exist_ok=True)
    path = os.path.join(out, f"exponents_n{n}.csv")
    head = ["k", "alpha", "orbit", "multiplicity", "f", "F", "cell_volume"]
    if n == 3:
        head += ["f_floor_law", "f_continuum"]
    with open(path, "w", newline="") as fh:
        w = csv.writer(fh)
        w.writerow(head)
        for P in problems:
            keys = [tuple(int(x) for x in ky) for ky in _keys(P)]
            for a, g, f in zip(P.sites, P.grp, P.f, strict=True):
                row = [
                    P.k,
                    " ".join(str(int(x)) for x in a),
                    " ".join(map(str, keys[g])),
                    int(P.counts[g]),
                    f"{f:.12g}",
                    f"{f / P.k:.12g}",
                    f"{P.volumes[g]:.12g}",
                ]
                if n == 3:
                    row += [
                        f"{torus_floor_law(a, P.k):.12g}",
                        f"{torus_continuum(a, P.k):.12g}",
                    ]
                w.writerow(row)
    return path


def _keys(P: LaguerreProblem | SplitProblem) -> list[tuple[int, ...]]:
    """S_n orbit keys, in the order of theta."""
    return P.keys if isinstance(P, SplitProblem) else P.skel.keys


def certify_problem(P: LaguerreProblem | SplitProblem) -> Fraction:
    """Exact rational certification; returns the max equal-volume deviation.

    A split solution is certified on the global problem: the weights are the same.
    """
    if isinstance(P, SplitProblem):
        G = LaguerreProblem(P.n, P.k, chi=P.chi)
        G.theta = P.theta.copy()
        P = G
    theta_q = P.rationalise()
    dev, _vols, _target = P.certify(theta_q)
    return dev


def print_table(P: LaguerreProblem | SplitProblem) -> None:
    """Print the exponents by S_n orbit."""
    tab = P.table()
    for i, ky in enumerate(_keys(P)):
        label = " ".join(map(str, ky))
        extra = ""
        if P.n == 3:
            extra = f"   (floor law {torus_floor_law(ky, P.k):.6g})"
        print(f"    f({label}) = {tab[ky]:.10g}   x{int(P.counts[i])}{extra}")


def main() -> None:
    """Run the diagonal-exponent command line (``posture --n N --k K``)."""
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument(
        "--n",
        type=int,
        required=True,
        help="3 = cubic curves, 4 = quartic K3 surfaces, 5 = quintic threefolds",
    )
    ap.add_argument("--k", type=int, default=None, help="single level")
    ap.add_argument("--kmin", type=int, default=2, help="first level of a sweep")
    ap.add_argument("--kmax", type=int, default=None, help="last level of a sweep")
    ap.add_argument(
        "--chi",
        type=float,
        default=2.0,
        help="2 pairs against |z^a|^2 (default), 1 against |z^a|",
    )
    ap.add_argument("--backend", default="auto", choices=["auto", "general"])
    ap.add_argument("--out", default=None, help="directory for exponents_n{n}.csv")
    ap.add_argument("--tol", type=float, default=1e-10)
    ap.add_argument(
        "--certify", action="store_true", help="exact rational certification (exact for n=3)"
    )
    ap.add_argument(
        "--split",
        action="store_true",
        help="facet-split solver: one flat problem on one facet (fast for large k)",
    )
    a = ap.parse_args()

    kmin, kmax = (a.k, a.k) if a.k is not None else (a.kmin, a.kmax)
    if kmax is None:
        ap.error("give --k for a single level or --kmax for a sweep")

    problems = solve_levels(a.n, kmin, kmax, a.chi, a.backend, a.tol, split=a.split)
    P = problems[-1]
    print_table(P)

    if a.certify:
        for P in problems:
            dev = certify_problem(P)
            print(f"  k={P.k:2d}  max|vol - target| = {dev}   (exact)")
            if a.n == 3:
                assert dev == 0, f"k={P.k}: nonzero exact deviation {dev}"

    if a.out:
        path = write_exponents(problems, a.n, a.out)
        print(f"  wrote {path}")


if __name__ == "__main__":
    main()
