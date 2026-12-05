#!/usr/bin/env python3
"""Compare the recorded ambient diagonal fits with the equal-volume exponents (paper Table 1).

For every allowed diagonal orbit with positive equal-volume exponent p = k f_alpha (torus
2 <= k <= 18, quartic K3 2 <= k <= 12), the relative discrepancy is |p_fit - p| / p, where
p_fit is minus the OLS slope of log|H_aa| (normalised by the largest absolute entry) against
log|n psi|. The fits are read from the fitting-window ablation of the balanced-metric runs
(`all_window_fits.csv`, one row per curve and window); this script fits nothing itself.

The window `10_100` is psi in [10, 100] with 34 points, as stated in the paper and in
arXiv:2607.25733, Appendix A. The window `original_nlog` is the earlier family-dependent
window psi in [10 n^(-2/3), 100 n^(-1/3)] with 38 points.

Torus exponents come from the floor law (paper eq. (A.1)); K3 exponents from
tables/exponents_n4.csv. Writes one JSON summary to --out.
"""

from __future__ import annotations

import argparse
import ast
import csv
import json
from pathlib import Path
from statistics import median

KMAX = {3: 18, 4: 12}


def floor_law(k: int, orbit: tuple[int, ...]) -> float:
    a, b = sorted(orbit, reverse=True)[:2]
    return ((k * k) // 4 - a * b) / k


def load(fits: Path, exponents_n4: Path, window: str) -> list[dict]:
    k3 = {}
    with exponents_n4.open(newline="") as handle:
        for row in csv.DictReader(handle):
            orbit = tuple(sorted(map(int, row["alpha"].split()), reverse=True))
            k3[int(row["k"]), orbit] = float(row["f"])
    rows: dict[tuple, dict] = {}
    with fits.open(newline="") as handle:
        for row in csv.DictReader(handle):
            if row["window"] != window or row["allowed_diagonal"] != "True":
                continue
            a, b = ast.literal_eval(row["s_a"]), ast.literal_eval(row["s_b"])
            n, k = int(row["n"]), int(row["k"])
            orbit = tuple(sorted(a, reverse=True))
            if a != b or n not in KMAX or not 2 <= k <= KMAX[n] or min(orbit) > 0:
                continue
            exponent = floor_law(k, orbit) if n == 3 else k3.get((k, orbit))
            if exponent is None or exponent <= 1e-9:
                continue
            fit = float(row["p"])
            rows.setdefault(
                (n, k, orbit),
                dict(
                    n=n,
                    k=k,
                    orbit=list(orbit),
                    exponent=exponent,
                    fit=fit,
                    fit_se=float(row["p_se"]),
                    relative_percent=100 * abs(fit - exponent) / exponent,
                ),
            )
    return list(rows.values())


def summary(rows: list[dict]) -> dict | None:
    if not rows:
        return None
    worst = max(rows, key=lambda row: row["relative_percent"])
    return {
        "fits": len(rows),
        "median_percent": median(row["relative_percent"] for row in rows),
        "max_percent": worst["relative_percent"],
        "worst": {key: worst[key] for key in ("k", "orbit", "fit", "exponent")},
    }


def family(rows: list[dict], n: int) -> dict:
    own = [row for row in rows if row["n"] == n]
    bands = {"p<2": (0, 2), "2<=p<4": (2, 4), "p>=4": (4, float("inf"))}
    return {
        "all": summary(own),
        "by_exponent": {
            name: summary([row for row in own if lo <= row["exponent"] < hi])
            for name, (lo, hi) in bands.items()
        },
        "by_degree": {
            str(k): summary([row for row in own if row["k"] == k])
            for k in sorted({row["k"] for row in own})
        },
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("--fits", type=Path, required=True)
    parser.add_argument("--exponents-n4", type=Path, default=Path("tables/exponents_n4.csv"))
    parser.add_argument("--out", type=Path, required=True)
    args = parser.parse_args()
    result = {"windows": {}, "k3_k2_pure_square_by_window": {}}
    for window in ("10_100", "original_nlog"):
        rows = load(args.fits, args.exponents_n4, window)
        result["windows"][window] = {"torus": family(rows, 3), "quartic_k3": family(rows, 4)}
    for window in ("10_100", "20_200", "30_300", "50_500", "100_1000"):
        (row,) = [
            row
            for row in load(args.fits, args.exponents_n4, window)
            if row["n"] == 4 and row["k"] == 2
        ]
        result["k3_k2_pure_square_by_window"][window] = {
            key: row[key] for key in ("fit", "fit_se", "exponent")
        }
    args.out.parent.mkdir(parents=True, exist_ok=True)
    args.out.write_text(json.dumps(result, indent=1) + "\n")


if __name__ == "__main__":
    main()
