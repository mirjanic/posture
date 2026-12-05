#!/usr/bin/env python3
"""Raw per-monomial output at a single (n, k).

    python -m posture.monomials --n 4 --k 12 --out tables
    python -m posture.monomials --n 3 --k 10 --psi 1e6 --certify
    python -m posture.monomials --n 3 --k 8 --stdout

`cli.py` sweeps k over a range and its exponents file is a by-product of
building the c_i fits; asking it for one level means pinning --kmin = --kmax
and getting the Richardson machinery (and its nan error bars) anyway.  This
module does the opposite: it solves *one* (n, k), runs no fits and no
extrapolation, and writes one row per allowed monomial alpha -- the raw solver
output, plus the orbit bookkeeping and cell volumes that the sweep drops.

WHAT A ROW CONTAINS.  For each allowed alpha (alpha in Z^n_{>=0}, sum = k,
min = 0; there are C(k+n-1,n-1) - C(k-1,n-1) of them):

    a1..an        the exponent vector itself, one column per coordinate
    alpha         the same, space joined, in the format cli.py writes
    orbit         S_n orbit label, sorted descending -- sites in one orbit
                  share f exactly, by symmetry, and the solver carries one
                  unknown per orbit rather than one per monomial
    multiplicity  size of that orbit
    f             the decay exponent, the solver's unknown
    F             f / k, the k-independent scaling function
    cell_volume   vol(Lag_alpha) at the solution.  The equal-volume condition
                  is exactly the statement that every one of these equals
                  vol_target = Vol(B) / N, so the spread across rows is the
                  residual, per monomial rather than aggregated.

COEFFICIENTS, NOT EXPONENTS.  f is an exponent; the balanced-metric
coefficient it governs appears only once the complex structure is fixed.  With
u_i = log|z_i| the tropicalisation of  sum z_i^n = n psi prod z_i  is
max(n u_1, ..., n u_n, t + sum u_i)  with

    t = log|n psi| ,

and the fixed point analysed in laguerre.py gives lambda_alpha = -t f_alpha
for the log-coefficient, hence

    coeff_alpha  ~  exp(-t f_alpha)  =  |n psi|^{-f_alpha}      (psi -> oo).

Pass --psi (or --t directly) and four more columns appear: t, lambda = -t f,
coeff = exp(lambda), and log10_coeff, the last because coeff underflows to 0.0
in double precision once t*f exceeds about 745 -- routine at the large |psi|
this expansion is about.  Two caveats on that relation.  It is leading order
in 1/t: the prefactor is (N/Vol) vol(Lag_alpha), which the equal-volume
condition sends to exactly 1 at the solution, so no constant survives, but
subleading corrections are not modelled.  And it inherits the chi convention
-- with the default chi = 2 the exponent pairs against |z^alpha|^2, matching
K = (1/k pi) log s^dag H s, which is the convention that reproduces the base
paper's fitted exponents.

EXACT MODE.  --certify snaps the numeric solution to rationals and recomputes
every representative cell in Fraction arithmetic, adding an f_rational column
and reporting the exact equal-volume deviation.  For n = 3 the conditions are
linear, so this is a genuine certificate and the deviation prints as 0; for
n >= 4 they are piecewise quadratic and the solution is algebraic, so a
nonzero deviation there measures how far the rational candidate is from the
truth and is not a solver failure.
"""

from __future__ import annotations

import argparse
import csv
import math
import os
import sys
from fractions import Fraction
from typing import Any

from .reference import torus_continuum, torus_floor_law
from .solver.laguerre import LaguerreProblem

__all__ = ["build", "monomial_rows", "t_from_psi", "write_monomials"]


def t_from_psi(n: int, psi: float) -> float:
    """The tropical parameter t = log|n psi| of the Dwork pencil."""
    if psi == 0:
        raise ValueError("psi = 0 is the singular fibre; t = log|n psi| diverges")
    return math.log(n * abs(psi))


def _exp(x: float) -> float:
    """exp that saturates instead of raising; underflow to 0.0 is intended."""
    try:
        return math.exp(x)
    except OverflowError:
        return math.inf


def monomial_rows(P, t: float | None = None, rationals=None) -> list[dict]:
    """One dict per allowed monomial, in the skeleton's site order.

    `P` must already be solved.  `t` adds the coefficient columns; `rationals`
    is a per-orbit list of Fractions as returned by `P.rationalise()`.
    """
    n, k = P.n, P.k
    keys = P.skel.keys
    rows = []
    for i, alpha in enumerate(P.sites):
        r = int(P.grp[i])
        f = float(P.f[i])
        row: dict[str, Any] = {f"a{j + 1}": int(alpha[j]) for j in range(n)}
        row["alpha"] = " ".join(str(int(x)) for x in alpha)
        row["orbit"] = " ".join(map(str, keys[r]))
        row["multiplicity"] = int(P.counts[r])
        row["f"] = f
        row["F"] = f / k
        row["cell_volume"] = float(P.volumes[r])
        if n == 3:
            row["f_floor_conjecture"] = torus_floor_law(alpha, k)
            row["f_continuum"] = torus_continuum(alpha, k)
        if rationals is not None:
            row["f_rational"] = str(rationals[r])
        if t is not None:
            lam = -t * f
            row["t"] = t
            row["lambda"] = lam
            row["coeff"] = _exp(lam)
            row["log10_coeff"] = lam / math.log(10.0)
        rows.append(row)
    return rows


def write_monomials(rows: list[dict], fh) -> None:
    """Write rows to an open text handle, floats at 12 significant digits."""
    w = csv.DictWriter(fh, fieldnames=list(rows[0].keys()))
    w.writeheader()
    for r in rows:
        w.writerow({key: (f"{v:.12g}" if isinstance(v, float) else v) for key, v in r.items()})


def build(
    n: int,
    k: int,
    chi: float = 2.0,
    backend: str = "auto",
    tol: float = 1e-10,
    out: str = "tables",
    t: float | None = None,
    psi: float | None = None,
    certify: bool = False,
    to_stdout: bool = False,
    verbose: bool = True,
):
    """Solve the single level (n, k) and write its per-monomial table.

    Returns (problem, rows, path); `path` is None when writing to stdout.
    """
    if t is None and psi is not None:
        t = t_from_psi(n, psi)

    P = LaguerreProblem(n, k, chi=chi, backend=backend).solve(tol=tol)

    rationals = None
    dev: Fraction | None = None
    target_q: Fraction | None = None
    if certify:
        rationals = P.rationalise()
        dev, _, target_q = P.certify(rationals)

    rows = monomial_rows(P, t=t, rationals=rationals)

    path = None
    if to_stdout:
        write_monomials(rows, sys.stdout)
    else:
        os.makedirs(out, exist_ok=True)
        path = os.path.join(out, f"monomials_n{n}_k{k}.csv")
        with open(path, "w", newline="") as fh:
            write_monomials(rows, fh)

    if verbose:
        report = sys.stderr if to_stdout else sys.stdout
        print(
            f"  n={n} k={k}  chi={chi}  sites={P.N}  orbits={P.M}  residual={P.residual:.1e}",
            file=report,
        )
        print(f"  vol_target = Vol(B)/N = {P.target:.12g}", file=report)
        if t is not None:
            print(f"  t = {t:.12g}   coeff = exp(-t f) = |n psi|^-f", file=report)
        if certify:
            print(f"  exact equal-volume deviation = {dev} (target {target_q})", file=report)
        if path is not None:
            print(f"  wrote {path}  ({len(rows)} rows)", file=report)
    return P, rows, path


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument(
        "--n", type=int, required=True, help="3 = Dwork torus, 4 = quartic K3, 5 = quintic"
    )
    ap.add_argument("--k", type=int, required=True, help="the single level to solve")
    ap.add_argument(
        "--chi", type=float, default=2.0, help="2 pairs against |z^a|^2 (default), 1 against |z^a|"
    )
    ap.add_argument("--backend", default="auto", choices=["auto", "general"])
    ap.add_argument("--tol", type=float, default=1e-10)
    ap.add_argument("--out", default="tables", help="output directory (default: tables)")
    ap.add_argument(
        "--stdout", action="store_true", help="write the CSV to stdout, diagnostics to stderr"
    )
    g = ap.add_mutually_exclusive_group()
    g.add_argument(
        "--psi",
        type=float,
        help="complex structure parameter; sets t = log|n psi| and adds the coefficient columns",
    )
    g.add_argument("--t", type=float, help="tropical parameter directly, instead of --psi")
    ap.add_argument(
        "--certify",
        action="store_true",
        help="add exact rational exponents and the exact deviation",
    )
    a = ap.parse_args()
    build(a.n, a.k, a.chi, a.backend, a.tol, a.out, a.t, a.psi, a.certify, a.stdout)


if __name__ == "__main__":
    main()
