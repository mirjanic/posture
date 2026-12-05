"""Measure continuum Cauchy rates from selected saved point weights.

Only exact rational point orbits and the vertex are streamed from each CSV;
full orbit tables are never loaded. Refined tables overlay the originals when
available. All reported rates and coefficients are numerical diagnostics, not
certified errors or exact asymptotic constants.

    uv run python scripts/continuum/refined_rate_analysis.py --n both
    uv run python scripts/continuum/refined_rate_analysis.py --n 4 \
        --source tables/n4 --refined tables/continuum/refined/n4 \
        --out tables/continuum/refined_rates
"""

from __future__ import annotations

import argparse
import csv
import json
import math
from dataclasses import dataclass
from decimal import Decimal, localcontext
from fractions import Fraction
from pathlib import Path


@dataclass(frozen=True)
class Point:
    """One rational site and its proposed continuum stratum."""

    name: str
    coordinates: tuple[Fraction, ...]
    stratum: str
    label: str

    def site(self, k: int) -> tuple[int, ...] | None:
        values = [value * k for value in self.coordinates]
        if any(value.denominator != 1 for value in values):
            return None
        return tuple(sorted(int(value) for value in values))


def points(n: int) -> list[Point]:
    """Return the requested commensurate probes in dimension n-2."""
    specifications = {
        4: [
            ("sigma_midpoint", "1/2 1/2 0 0", "sigma", r"$\Sigma$: edge midpoint"),
            ("facet_barycentre", "1/3 1/3 1/3 0", "regular", "Facet barycentre"),
            ("edge_three_quarters", "3/4 1/4 0 0", "regular", "Edge 3/4"),
            ("generic_facet", "1/2 1/4 1/4 0", "regular", "Facet (1/2, 1/4, 1/4)"),
            ("edge_offset_1_16", "9/16 7/16 0 0", "regular", "Edge offset 1/16"),
            ("edge_offset_1_32", "17/32 15/32 0 0", "regular", "Edge offset 1/32"),
            ("edge_offset_1_64", "33/64 31/64 0 0", "regular", "Edge offset 1/64"),
        ],
        5: [
            ("sigma_face_barycentre", "1/3 1/3 1/3 0 0", "sigma", r"$\Sigma$: face junction"),
            ("sigma_branch", "2/5 2/5 1/5 0 0", "sigma", r"$\Sigma$: branch (2/5, 2/5, 1/5)"),
            ("sigma_edge_midpoint", "1/2 1/2 0 0 0", "sigma", r"$\Sigma$: edge junction"),
            ("edge_three_quarters", "3/4 1/4 0 0 0", "regular", "Edge 3/4"),
            ("facet_barycentre", "1/4 1/4 1/4 1/4 0", "regular", "Facet barycentre"),
        ],
    }
    return [
        Point(name, tuple(Fraction(value) for value in coords.split()), stratum, label)
        for name, coords, stratum, label in specifications[n]
    ]


def selected_levels(n: int, maximum: int) -> list[int]:
    """Select dense small ladders and useful high-level doubling chains."""
    if n == 4:
        levels = set(range(12, min(432, maximum) + 1, 12))
        levels.update(range(18, min(432, maximum) + 1, 18))
        levels.update(
            [
                225,
                450,
                576,
                600,
                648,
                720,
                768,
                864,
                900,
                960,
                1008,
                1152,
                1200,
                1296,
                1440,
                1536,
                1728,
                1800,
            ]
        )
    else:
        levels = set(range(12, maximum + 1, 12))
        levels.update(range(18, maximum + 1, 18))
        levels.update(range(20, maximum + 1, 20))
        levels.update([30, 50, 75, 150, 300])
    return sorted(level for level in levels if 6 <= level <= maximum)


def dimension_directory(path: str, n: int, *, both: bool) -> Path:
    """Allow a direct n-directory, a common parent, or a {n} template."""
    candidate = Path(path.format(n=n))
    if "{n}" in path or candidate.name == f"n{n}":
        return candidate
    child = candidate / f"n{n}"
    if child.is_dir() or both:
        return child
    return candidate


def index_tables(directory: Path) -> dict[int, Path]:
    """Index saved levels without assuming a fixed zero-padding width."""
    result = {}
    for path in sorted(directory.glob("k*.csv")):
        if path.stem[1:].isdigit():
            k = int(path.stem[1:])
            if k in result:
                raise ValueError(f"duplicate level {k} in {directory}")
            result[k] = path
    return result


def read_points(path: Path, n: int, k: int, probes: list[Point]) -> dict[str, str]:
    """Stream exact sorted-orbit prefixes, keeping decimal weight strings."""
    wanted = {(0,) * (n - 1) + (k,): "vertex"}
    wanted.update({site: point.name for point in probes if (site := point.site(k)) is not None})
    prefixes = {
        f"{n},{k},{','.join(map(str, site))},".encode(): name for site, name in wanted.items()
    }
    all_prefixes = tuple(prefixes)
    found: dict[str, str] = {}
    with path.open("rb") as handle:
        header = handle.readline().decode().strip().split(",")
        expected = ["n", "k", *[f"a{i}" for i in range(1, n + 1)], "f"]
        if header != expected:
            raise ValueError(f"unexpected table columns in {path}: {header}")
        for line in handle:
            if line.startswith(all_prefixes):
                prefix, name = next(
                    (prefix, name) for prefix, name in prefixes.items() if line.startswith(prefix)
                )
                found[name] = line[len(prefix) :].strip().decode()
                if len(found) == len(wanted):
                    break
    if len(found) != len(wanted):
        missing = set(wanted.values()) - found.keys()
        raise ValueError(f"missing exact point orbits in {path}: {sorted(missing)}")
    return found


def metadata(path: Path) -> dict:
    """Read only the small sidecar metadata useful for numerical qualification."""
    sidecar = path.with_suffix(".json")
    if not sidecar.exists():
        return {}
    record = json.loads(sidecar.read_text())
    return {
        key: record[key]
        for key in ("residual", "initial_residual", "solver", "seconds")
        if key in record
    }


def relative(weights: dict[str, str], name: str, k: int) -> Decimal:
    """Subtract the vertex before normalization, preserving stored digits."""
    return (Decimal(weights[name]) - Decimal(weights["vertex"])) / Decimal(k)


def diagnostic_rows(point_rows: list[dict], probes: list[Point], n: int) -> list[dict]:
    """Compute continuum-free scaled differences and doubling diagnostics."""
    data = {(row["point"], row["k"]): row for row in point_rows}
    diagnostics = []
    for point in probes:
        for k in sorted(row["k"] for row in point_rows if row["point"] == point.name):
            if (point.name, 2 * k) not in data:
                continue
            first, second = data[point.name, k], data[point.name, 2 * k]
            row = dict(
                n=n,
                point=point.name,
                stratum=point.stratum,
                k=k,
                k2=2 * k,
                k4=4 * k if (point.name, 4 * k) in data else None,
                residue=k % (n - 1),
                residue_stable=k % (n - 1) == 0,
                any_refined=first["refined"] or second["refined"],
                refined_k=first["refined"],
                refined_2k=second["refined"],
                refined_4k=None,
                fully_refined_pair=first["refined"] and second["refined"],
                fully_refined_triplet=False,
                all_refined=False,
            )
            for version in ("baseline", "overlay"):
                delta = Decimal(first[f"relative_{version}_decimal"]) - Decimal(
                    second[f"relative_{version}_decimal"]
                )
                scaled = Decimal(k * k) * delta
                row[f"delta_{version}"] = float(delta)
                row[f"E_{version}"] = float(scaled)
                row[f"a_{version}"] = None
                row[f"p_eff_{version}"] = None
                row[f"delta_sign_change_{version}"] = None
                if row["k4"] is not None:
                    fourth = data[point.name, 4 * k]
                    row["refined_4k"] = fourth["refined"]
                    row["fully_refined_triplet"] = (
                        first["refined"] and second["refined"] and fourth["refined"]
                    )
                    row["all_refined"] = row["fully_refined_triplet"]
                    delta_next = Decimal(second[f"relative_{version}_decimal"]) - Decimal(
                        fourth[f"relative_{version}_decimal"]
                    )
                    scaled_next = Decimal(4 * k * k) * delta_next
                    row[f"a_{version}"] = float(scaled_next - scaled) / (0.75 * math.log(2))
                    row[f"delta_sign_change_{version}"] = bool(delta * delta_next < 0)
                    if delta and delta_next:
                        row[f"p_eff_{version}"] = math.log2(abs(float(delta / delta_next)))
                    row["any_refined"] |= fourth["refined"]
            row["E_overlay_minus_baseline"] = row["E_overlay"] - row["E_baseline"]
            row["a_overlay_minus_baseline"] = (
                row["a_overlay"] - row["a_baseline"] if row["a_overlay"] is not None else None
            )
            diagnostics.append(row)
    return diagnostics


def descriptive_fits(diagnostics: list[dict], probes: list[Point], n: int) -> list[dict]:
    """Compare finite-window plateaux, logarithms, and possible curvature.

    These unweighted regressions describe stored samples. Their RMS values
    are not statistical uncertainty or certified continuum remainder bounds.
    """
    import numpy as np

    fits = []
    for point in probes:
        all_rows = [
            row for row in diagnostics if row["point"] == point.name and row["residue_stable"]
        ]
        if not all_rows:
            continue
        maximum = max(row["k"] for row in all_rows)
        for fraction in (0.125, 0.25, 0.5):
            selected = [row for row in all_rows if row["k"] >= maximum * fraction]
            if len(selected) < 4:
                continue
            k = np.asarray([row["k"] for row in selected], dtype=float)
            values = np.asarray([row["E_overlay"] for row in selected])
            logk = np.log(k)
            models = {
                "E_plateau": np.ones((len(k), 1)),
                "E_linear_log_k": np.column_stack((np.ones(len(k)), logk)),
                "E_log_k_plus_loglog_k": np.column_stack((np.ones(len(k)), logk, np.log(logk))),
                "E_log_k_plus_inverse_k": np.column_stack((np.ones(len(k)), logk, 1 / k)),
                "E_Cauchy_log_k_plus_loglog_k": np.column_stack(
                    (np.ones(len(k)), logk, np.log(logk) - 0.25 * np.log(logk + math.log(2)))
                ),
                "E_plateau_plus_inverse_k": np.column_stack((np.ones(len(k)), 1 / k)),
            }
            for model, design in models.items():
                if len(k) < design.shape[1] + 2:
                    continue
                coefficients, _, _, singular = np.linalg.lstsq(design, values, rcond=None)
                residual = values - design @ coefficients
                orthogonal, _ = np.linalg.qr(design)
                leverage = np.sum(orthogonal**2, axis=1)
                loo = residual / np.maximum(1 - leverage, np.finfo(float).eps)
                fits.append(
                    dict(
                        n=n,
                        point=point.name,
                        stratum=point.stratum,
                        model=model,
                        kmin=int(k.min()),
                        kmax=int(k.max()),
                        samples=len(k),
                        coefficients=coefficients.tolist(),
                        rms=float(np.sqrt(np.mean(residual**2))),
                        leave_one_out_rms=float(np.sqrt(np.mean(loo**2))),
                        condition=float(singular[0] / singular[-1]),
                        implied_log_coefficient=(
                            float(4 * coefficients[1] / 3) if "log_k" in model else None
                        ),
                        fully_refined_pairs=sum(row["fully_refined_pair"] for row in selected),
                        qualification="descriptive finite-window fit; RMS is not uncertainty",
                    )
                )
    return fits


def write_csv(path: Path, rows: list[dict]) -> None:
    """Write a rectangular artifact, allowing empty diagnostics."""
    if not rows:
        path.write_text("")
        return
    fields = list(dict.fromkeys(key for row in rows for key in row))
    with path.open("w", newline="") as handle:
        writer = csv.DictWriter(handle, fieldnames=fields)
        writer.writeheader()
        writer.writerows(rows)


def plot_dimension(
    prefix: Path, n: int, probes: list[Point], records: list[dict], diagnostics: list[dict]
) -> list[str]:
    """Export independent diagnostic plots with numerical-status labels."""
    import matplotlib

    matplotlib.use("Agg")
    import matplotlib.pyplot as plt

    plt.rcParams.update({"font.size": 9, "axes.spines.top": False, "axes.spines.right": False})
    fig, axes = plt.subplots(2, 2, figsize=(11.4, 7.7), layout="constrained")
    colors = ("#b64328", "#aa6b10", "#2468a2", "#45814b", "#874e9f", "#7b6b52", "#a84985")
    for color, point in zip(colors[: len(probes)], probes, strict=True):
        series = [row for row in diagnostics if row["point"] == point.name]
        stable = [row for row in series if row["residue_stable"]]
        mixed = [row for row in series if not row["residue_stable"]]
        axes[0, 0].plot(
            [row["k"] for row in stable],
            [row["E_overlay"] for row in stable],
            "o-",
            ms=3,
            lw=1.1,
            color=color,
            mfc="white",
            label=point.label,
        )
        refined_pairs = [row for row in stable if row["fully_refined_pair"]]
        axes[0, 0].plot(
            [row["k"] for row in refined_pairs],
            [row["E_overlay"] for row in refined_pairs],
            "o",
            ms=4,
            color=color,
        )
        if mixed:
            axes[0, 0].plot(
                [row["k"] for row in mixed],
                [row["E_overlay"] for row in mixed],
                "x",
                ms=5,
                color=color,
            )
        for ax, quantity in ((axes[0, 1], "a_overlay"), (axes[1, 0], "p_eff_overlay")):
            usable = [row for row in stable if row[quantity] is not None]
            ax.plot(
                [row["k"] for row in usable],
                [row[quantity] for row in usable],
                "o-",
                ms=3,
                lw=1.1,
                color=color,
                mfc="white",
            )
            refined_triplets = [row for row in usable if row["fully_refined_triplet"]]
            ax.plot(
                [row["k"] for row in refined_triplets],
                [row[quantity] for row in refined_triplets],
                "o",
                ms=4,
                color=color,
            )
            other = [row for row in mixed if row[quantity] is not None]
            ax.plot(
                [row["k"] for row in other],
                [row[quantity] for row in other],
                "x",
                ms=5,
                color=color,
            )
        changes = [row for row in records if row["point"] == point.name and row["refined"]]
        axes[1, 1].plot(
            [row["k"] for row in changes],
            [row["k2_overlay_minus_baseline"] for row in changes],
            "o-",
            ms=4,
            color=color,
        )
    axes[0, 0].set_ylabel(r"$E_k=k^2(\mathrm{rel}_k-\mathrm{rel}_{2k})$")
    axes[0, 0].legend(fontsize=8)
    axes[0, 1].set_ylabel(r"$a_k=(E_{2k}-E_k)/(\frac{3}{4}\log 2)$")
    axes[0, 1].axhline(0, color="0.6", lw=0.7)
    axes[1, 0].set_ylabel(r"$p_{\rm eff}=\log_2|\Delta_k/\Delta_{2k}|$")
    axes[1, 0].axhline(2, color="0.6", lw=0.7, ls="--")
    axes[1, 1].set_ylabel(r"$k^2(\mathrm{rel}_{\rm refined}-\mathrm{rel}_{\rm baseline})$")
    axes[1, 1].axhline(0, color="0.6", lw=0.7)
    if not any(row["refined"] for row in records):
        axes[1, 1].text(
            0.5,
            0.5,
            "No refined levels available",
            transform=axes[1, 1].transAxes,
            ha="center",
            va="center",
            color="0.4",
        )
    for ax in axes.flat:
        ax.set_xlabel("k")
        ax.set_xscale("log", base=2)
        ax.grid(alpha=0.18)
    title = "K3" if n == 4 else "Quintic"
    fig.suptitle(f"{title}: numerical Cauchy-rate diagnostics; vertex gauge", fontsize=13)
    fig.supxlabel(
        "Filled markers: fully refined pair/triplet; open: some baseline. "
        "Crosses: mixed residues. Numerical evidence only.",
        fontsize=8,
    )
    artifacts = []
    for suffix in ("png", "pdf"):
        path = Path(f"{prefix}_n{n}.{suffix}")
        fig.savefig(path, dpi=180)
        artifacts.append(str(path))
    plt.close(fig)
    return artifacts


def analyze_dimension(args: argparse.Namespace, n: int) -> tuple[list[dict], list[dict], dict]:
    """Read selected baseline/refined weights and calculate one dimension."""
    baseline_dir = dimension_directory(args.source, n, both=args.n == "both")
    refined_dir = dimension_directory(args.refined, n, both=args.n == "both")
    baseline = index_tables(baseline_dir)
    refined = index_tables(refined_dir)
    maximum = args.kmax or (1800 if n == 4 else 300)
    levels = selected_levels(n, maximum)
    if args.levels:
        levels = sorted({int(value) for value in args.levels.split(",")})
    if len(levels) > args.max_files:
        raise ValueError(f"selected {len(levels)} levels for n={n}, exceeding --max-files")
    probes = points(n)
    rows, sources, missing = [], [], []
    for k in levels:
        if k not in baseline:
            missing.append(k)
            continue
        original = read_points(baseline[k], n, k, probes)
        overlay = read_points(refined[k], n, k, probes) if k in refined else original
        sources.append(
            dict(
                k=k,
                baseline=str(baseline[k]),
                refined=str(refined.get(k, "")),
                baseline_metadata=metadata(baseline[k]),
                refined_metadata=metadata(refined[k]) if k in refined else {},
            )
        )
        for point in probes:
            if point.name not in original:
                continue
            rel_original = relative(original, point.name, k)
            rel_overlay = relative(overlay, point.name, k)
            rows.append(
                dict(
                    n=n,
                    k=k,
                    point=point.name,
                    stratum=point.stratum,
                    coordinates=" ".join(map(str, point.coordinates)),
                    residue=k % (n - 1),
                    refined=k in refined,
                    relative_baseline=float(rel_original),
                    relative_overlay=float(rel_overlay),
                    relative_baseline_decimal=str(rel_original),
                    relative_overlay_decimal=str(rel_overlay),
                    k2_overlay_minus_baseline=float(Decimal(k * k) * (rel_overlay - rel_original)),
                )
            )
        print(
            f"n={n} k={k}: read {len(original) - 1} probes"
            f"{' + refined overlay' if k in refined else ''}",
            flush=True,
        )
    diagnostics = diagnostic_rows(rows, probes, n)
    return (
        rows,
        diagnostics,
        dict(
            n=n,
            source=str(baseline_dir),
            refined=str(refined_dir),
            selected_levels=levels,
            missing_levels=missing,
            files_read=len(sources),
            refined_files_read=sum(bool(row["refined"]) for row in sources),
            sources=sources,
        ),
    )


def compact_summary(
    prefix: Path,
    args: argparse.Namespace,
    diagnostics: list[dict],
    records: list[dict],
    fits: list[dict],
    dimensions: tuple[int, ...],
    scopes: list[dict],
) -> None:
    """Write small numerical summaries with explicit provenance and limits."""
    latest = []
    for n in dimensions:
        for point in points(n):
            usable = [
                row
                for row in diagnostics
                if row["n"] == n
                and row["point"] == point.name
                and row["residue_stable"]
                and row["a_overlay"] is not None
            ]
            latest.extend(usable[-args.top :])
    changes = {
        str(n): max(
            (abs(row["k2_overlay_minus_baseline"]) for row in records if row["n"] == n), default=0
        )
        for n in dimensions
    }
    concise_fits = [row for row in fits if row["stratum"] == "sigma"]
    scope = [
        dict(
            n=row["n"],
            selected_levels=row["selected_levels"],
            selected_count=len(row["selected_levels"]),
            baseline_files=row["files_read"],
            refined_files=row["refined_files_read"],
            missing_levels=row["missing_levels"],
        )
        for row in scopes
    ]
    result = dict(
        status="empirical; finite levels do not establish exact rates or coefficients",
        qualifications=[
            "Vertex gauge and stable vertex residue classes are used in this summary.",
            "all_refined means all three levels use separately polished output files.",
            "A polished output may retain its original weights if no improvement was accepted.",
            "Regular points close to Sigma can exhibit long logarithmic-looking transients.",
            "Quintic Sigma-junction drift does not settle a single-logarithm asymptotic law.",
            "Descriptive fit RMS is not statistical uncertainty or a certified remainder bound.",
        ],
        latest_stable_triplets=[
            {
                key: row[key]
                for key in (
                    "n",
                    "point",
                    "stratum",
                    "k",
                    "k2",
                    "k4",
                    "E_overlay",
                    "a_overlay",
                    "p_eff_overlay",
                    "all_refined",
                    "E_overlay_minus_baseline",
                    "a_overlay_minus_baseline",
                )
            }
            for row in latest
        ],
        scope=scope,
        maximum_point_correction_k2_units=changes,
        singular_descriptive_fits=concise_fits,
    )
    Path(f"{prefix}_summary.json").write_text(json.dumps(result, indent=2) + "\n")
    markdown = [
        "# Numerical continuum-rate diagnostics",
        "",
        "All estimates are empirical. Sampled levels do not prove an asymptotic rate.",
        "Vertex gauge; only doubling triplets preserving the vertex residue class are shown.",
        "",
        "Scope: "
        + "; ".join(
            f"n={row['n']}: {row['baseline_files']} selected saved levels, "
            f"{row['refined_files']} refined overlays, maximum k={max(row['selected_levels'])}"
            for row in scope
        )
        + ".",
        "",
        "| n | Point | k / 2k / 4k | E_k | a_k | p_eff | All refined |",
        "|---|---|---|---:|---:|---:|:---:|",
    ]
    for row in latest:
        markdown.append(
            f"| {row['n']} | {row['point']} | {row['k']} / {row['k2']} / {row['k4']} "
            f"| {row['E_overlay']:.9g} | {row['a_overlay']:.9g} "
            f"| {row['p_eff_overlay']:.7g} | {'yes' if row['all_refined'] else 'no'} |"
        )
    markdown.extend(
        [
            "",
            "An all-refined triplet uses three separately polished output files; "
            "a level may retain its original weights when no smaller residual was accepted.",
            "",
            "Maximum sampled baseline-to-polished change in k² weight units: "
            + "; ".join(f"n={n}: {changes[str(n)]:.3e}" for n in dimensions)
            + ".",
            "",
            "Regular points near Sigma can have long transients. "
            "The quintic junction data do not settle a single-logarithm asymptotic law. "
            "A fit with a loglog correction is a descriptive alternative, not a proof.",
            "",
        ]
    )
    markdown.extend(
        [
            "",
            "Descriptive model comparison on the narrowest stored high-k window "
            "for each singular probe. The log and plateau-plus-1/k models have the same "
            "number of parameters. Smaller residuals do not establish an asymptotic law. "
            "Leave-one-out RMS is a fit diagnostic, not uncertainty.",
            "",
            "| n | Point | Window | Model | RMS | Leave-one-out RMS | Log coefficient proxy |",
            "|---|---|---|---|---:|---:|---:|",
        ]
    )
    for n in dimensions:
        for point in points(n):
            candidates = [
                row
                for row in fits
                if row["n"] == n and row["point"] == point.name and point.stratum == "sigma"
            ]
            if not candidates:
                continue
            lower = max(row["kmin"] for row in candidates)
            for row in candidates:
                if row["kmin"] != lower:
                    continue
                proxy = row["implied_log_coefficient"]
                proxy_text = f"{proxy:.7g}" if proxy is not None else "-"
                markdown.append(
                    f"| {n} | {point.name} | {row['kmin']}-{row['kmax']} | {row['model']} "
                    f"| {row['rms']:.3e} | {row['leave_one_out_rms']:.3e} | {proxy_text} |"
                )
    summary_path = Path(args.summary) if args.summary else Path(f"{prefix}_summary.md")
    summary_path.parent.mkdir(parents=True, exist_ok=True)
    summary_path.write_text("\n".join(markdown))


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", choices=("4", "5", "both"), default="both")
    parser.add_argument(
        "--source", default="tables", help="n-directory, common parent, or {n} template"
    )
    parser.add_argument(
        "--refined", default="tables/continuum/refined", help="optional overlay directory"
    )
    parser.add_argument("--out", default="tables/continuum/refined_rates", help="artifact prefix")
    parser.add_argument("--levels", help="optional explicit comma-separated levels")
    parser.add_argument("--kmax", type=int, help="override default maximum 1800/300")
    parser.add_argument(
        "--max-files", type=int, default=80, help="maximum selected files per dimension"
    )
    parser.add_argument("--no-plots", action="store_true")
    parser.add_argument("--summary", help="optional Markdown summary path; JSON is also written")
    parser.add_argument(
        "--top", type=int, default=3, help="latest stable triplets per summary probe"
    )
    args = parser.parse_args()
    prefix = Path(args.out)
    prefix.parent.mkdir(parents=True, exist_ok=True)
    dimensions = (4, 5) if args.n == "both" else (int(args.n),)
    all_points, all_diagnostics, summaries, figures, fits = [], [], [], [], []
    with localcontext() as context:
        context.prec = 50
        for n in dimensions:
            point_rows, diagnostics, summary = analyze_dimension(args, n)
            all_points.extend(point_rows)
            all_diagnostics.extend(diagnostics)
            fits.extend(descriptive_fits(diagnostics, points(n), n))
            summaries.append(summary)
            if not args.no_plots:
                figures.extend(plot_dimension(prefix, n, points(n), point_rows, diagnostics))
    write_csv(Path(f"{prefix}_points.csv"), all_points)
    write_csv(Path(f"{prefix}_diagnostics.csv"), all_diagnostics)
    csv_fits = [{**row, "coefficients": json.dumps(row["coefficients"])} for row in fits]
    write_csv(Path(f"{prefix}_fits.csv"), csv_fits)
    result = dict(
        status="numerical evidence only; no certified rate or exact leading coefficient",
        gauge="point weight minus vertex weight, divided by k",
        arithmetic="50-digit Decimal arithmetic on stored CSV decimal strings",
        residue_warning=(
            "A doubling triplet mixes vertex residue classes unless k is divisible by n-1."
        ),
        dimensions=summaries,
        points=all_points,
        diagnostics=all_diagnostics,
        descriptive_fits=fits,
        figures=figures,
    )
    Path(f"{prefix}.json").write_text(json.dumps(result, indent=2, allow_nan=False) + "\n")
    compact_summary(prefix, args, all_diagnostics, all_points, fits, dimensions, summaries)
    print(f"Saved {prefix}.json, point/diagnostic CSVs and {len(figures)} plots.")
    for n in dimensions:
        for point in points(n):
            stable = [
                row
                for row in all_diagnostics
                if row["n"] == n
                and row["point"] == point.name
                and row["residue_stable"]
                and row["a_overlay"] is not None
            ]
            if stable:
                row = stable[-1]
                print(
                    f"n={n} {point.name}: largest stable triplet "
                    f"{row['k']}/{row['k2']}/{row['k4']}, "
                    f"E={row['E_overlay']:+.9g}, a={row['a_overlay']:+.9g}, "
                    f"p={row['p_eff_overlay']:.7g}, "
                    f"fully_refined={row['fully_refined_triplet']}"
                )


if __name__ == "__main__":
    main()
