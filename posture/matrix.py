#!/usr/bin/env python3
"""Tabulate every entry of the balanced matrix H at a given level.

    python -m posture.matrix --n 4 --kmax 12 --out tables

For each pair of degree-$k$ monomials this records the decay exponent of
H[z^alpha conj(z^beta)], its leading prefactor, and the class of entry. All of it
is generated from the allowed diagonal alone: the equal-volume solve supplies
`f`, and the selection rule, the envelope construction and the forbidden-index
reduction generate everything else, so no independent input enters.

For n = 3 the results are rational and `analysis.offdiagonal.torus_exponent`
returns them in closed form. For n >= 4 the allowed diagonal is algebraic and
the entries are computed numerically; the structure of the computation is
identical.

Columns
    n, k              family and level
    alpha, beta       exponent vectors, space separated
    kind              allowed-diagonal | forbidden-diagonal | off-diagonal
    phi               decay exponent, H ~ prefactor * |n psi|^-phi
    prefactor         leading constant, or blank when the argmax is degenerate
    codim             codimension of the argmax; nonzero means an extra
                      (log |n psi|)^-codim factor in place of a constant
    route             the allowed pair the entry reduces to
    cost              powers of |n psi| spent reducing forbidden indices
"""

from __future__ import annotations

import argparse
import math
import os

from .analysis.offdiagonal import entry_exponent, monomials
from .core.monomials import orbit_key
from .solver.laguerre import LaguerreProblem

__all__ = ["build", "classify", "matrix_rows", "monomials", "write_parquet"]


def classify(a, b) -> str:
    """Class of the entry: allowed-diagonal, forbidden-diagonal or off-diagonal."""
    if a == b:
        return "allowed-diagonal" if min(a) == 0 else "forbidden-diagonal"
    return "off-diagonal"


def matrix_rows(P, diagonal: bool = True) -> list[dict]:
    """Every entry at level P.k that the construction reaches.

    H is Hermitian, so one of each pair is kept.  diagonal=True keeps a <= b
    (including the allowed- and forbidden-diagonal entries); diagonal=False
    keeps only the strict pairs a < b.
    """
    mons = list(monomials(P.n, P.k))
    rows = []
    for a in mons:
        for b in mons:
            if a > b or (a == b and not diagonal):
                continue
            r = entry_exponent(P, a, b)
            if r.get("phi") is None:
                continue  # off the difference rays
            rows.append(
                dict(
                    n=P.n,
                    k=P.k,
                    alpha=" ".join(map(str, a)),
                    beta=" ".join(map(str, b)),
                    kind=classify(a, b),
                    phi=float(r["phi"]),
                    prefactor=(math.nan if r.get("prefactor") is None else float(r["prefactor"])),
                    codim=("" if r.get("codim") is None else int(r["codim"])),
                    route=" | ".join(" ".join(map(str, x)) for x in r["route"])
                    if r.get("route")
                    else "",
                    cost=int(r.get("cost", 0)),
                    orbit_alpha=" ".join(map(str, orbit_key(a))),
                )
            )
    rows.sort(key=lambda r: (r["phi"], r["alpha"], r["beta"]))
    return rows


def write_parquet(rows: list[dict], path: str) -> None:
    """Write the rows as a parquet table; needs the optional 'tables' extra."""
    try:
        import pandas as pd

        pd.DataFrame(rows).to_parquet(path, index=False)
    except ImportError as exc:
        raise ImportError(
            "parquet output needs pandas and pyarrow: "
            "install the 'tables' extra (uv sync --extra tables)"
        ) from exc


def build(
    n: int,
    kmin: int,
    kmax: int,
    out: str = "tables",
    tol: float = 1e-11,
    parquet: bool = True,
    verbose: bool = True,
):
    """Solve levels kmin..kmax, tabulate every entry, write CSV and parquet.

    Returns (rows, csv_path); the parquet table sits next to the CSV.
    """
    import csv

    os.makedirs(out, exist_ok=True)
    allrows = []
    for k in range(kmin, kmax + 1):
        P = LaguerreProblem(n, k).solve(tol=tol)
        rows = matrix_rows(P)
        allrows += rows
        if verbose:
            kinds = {}
            for r in rows:
                kinds[r["kind"]] = kinds.get(r["kind"], 0) + 1
            print(
                f"  n={n} k={k:2d}  sites={P.N:5d}  residual={P.residual:.1e}  "
                f"entries={len(rows):6d}  {kinds}",
                flush=True,
            )
    path = os.path.join(out, f"matrix_n{n}_k{kmin}_{kmax}.csv")
    with open(path, "w", newline="") as fh:
        w = csv.DictWriter(fh, fieldnames=list(allrows[0].keys()))
        w.writeheader()
        w.writerows(allrows)
    if verbose:
        print(f"  wrote {path} ({len(allrows)} rows)")
    if parquet:
        pq_path = os.path.join(out, f"matrix_n{n}_k{kmin}_{kmax}.parquet")
        write_parquet(allrows, pq_path)
        if verbose:
            print(f"  wrote {pq_path}")
    return allrows, path


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("--n", type=int, default=4)
    ap.add_argument("--kmin", type=int, default=2)
    ap.add_argument("--kmax", type=int, required=True)
    ap.add_argument("--out", default="tables")
    ap.add_argument("--tol", type=float, default=1e-11)
    ap.add_argument(
        "--no-parquet", action="store_true", help="write only the CSV (no pandas needed)"
    )
    a = ap.parse_args()
    build(a.n, a.kmin, a.kmax, a.out, a.tol, parquet=not a.no_parquet)


if __name__ == "__main__":
    main()
