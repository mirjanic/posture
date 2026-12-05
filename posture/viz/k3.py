"""Plot equal-volume Laguerre cell partitions on each triangle face of the K3 boundary tetrahedron.

Features:
- Standard Blue -> Orange -> Green -> Red color palette (full primary fill)
- Monomial lattice points displayed as slightly smaller black dots (markersize 1.5)
- Boundary-crossing cells (cells split across face edges, area < target) shaded with white hatching
- Contained cells (100% volume on single face, area == target) rendered in solid primary orbit color
- No text in figures

matplotlib is an optional extra (`uv sync --extra viz`) and is imported
lazily inside the plotting functions, so importing this module works without
it.
"""

from __future__ import annotations

import argparse
import os
from collections.abc import Sequence
from typing import TYPE_CHECKING

import numpy as np

from ..core.cells import candidate_sites, cell_rows, clip_halfplane
from ..paths import FIGURES
from ..solver.laguerre import LaguerreProblem

if TYPE_CHECKING:
    import matplotlib.pyplot as plt

__all__ = [
    "FACE_INFO",
    "STANDARD_PALETTE",
    "bary_to_equilateral_2d",
    "build_problem",
    "extract_face_polygons",
    "get_face_lattice_points",
    "plot_comparison_multi_k",
    "plot_k3_faces_single_k",
    "plot_unfolded_tetrahedron_net",
    "render_cell_polygon",
]

STANDARD_PALETTE = [
    "#1F77B4",  # Blue
    "#FF7F0E",  # Orange
    "#2CA02C",  # Green
    "#D62728",  # Red
    "#9467BD",  # Purple
    "#8C564B",  # Brown
    "#E377C2",  # Pink
    "#7F7F7F",  # Gray
]

#: chart index -> (face label, active barycentric coordinates) on the K3
#: boundary tetrahedron: chart c of the n = 4 skeleton is the facet where
#: barycentric coordinate 3 - c vanishes.
FACE_INFO: tuple[tuple[str, tuple[int, int, int]], ...] = (
    ("F_3 (y_3=0)", (0, 1, 2)),
    ("F_2 (y_2=0)", (0, 1, 3)),
    ("F_1 (y_1=0)", (0, 2, 3)),
    ("F_0 (y_0=0)", (1, 2, 3)),
)


def extract_face_polygons(prob: LaguerreProblem, chart_idx: int) -> list[dict]:
    """Extract 2D polygon vertices and normalized volume for active cells on a chart.

    This is the clipping pipeline of `posture.core.cells.cell_2d` rebuilt on the
    public constraint assembly (`cell_rows`, `candidate_sites`,
    `clip_halfplane`): the volume backend discards the polygon, which the
    figures need.  `prob.f` must be populated (solve first, or set it
    directly for a comparison potential).
    """
    skel = prob.skel
    chart = skel.charts[chart_idx]
    f = prob.f

    out = []
    for i in range(prob.N):
        A, b = cell_rows(chart, f, i)
        V = chart.simplex
        rem, s_at_v = candidate_sites(V, A, b, i)
        if len(rem):
            rem = rem[np.argsort(s_at_v[:, rem].min(axis=0))]

        poly, edges, pos = V, [-1, -1, -1], 0
        empty = False
        while pos < len(rem):
            for _ in range(6):
                if pos >= len(rem):
                    break
                j = rem[pos]
                pos += 1
                poly, edges, empty = clip_halfplane(poly, edges, A[j], b[j], j)
                if empty:
                    break
            if empty:
                break
            if pos < len(rem):
                tail = rem[pos:]
                keep = (poly @ A[tail].T + b[tail]).min(axis=0) < 1e-12
                rem = np.concatenate([rem[:pos], tail[keep]])

        if not empty and len(poly) >= 3:
            bary = skel.chart_to_bary(chart, poly)
            x, y = poly[:, 0], poly[:, 1]
            area_chart = 0.5 * abs(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1)))
            area_norm = area_chart * chart.weight

            out.append(
                {
                    "site_idx": i,
                    "site": prob.sites[i],
                    "orbit_key": tuple(sorted([int(a) for a in prob.sites[i]], reverse=True)),
                    "orbit_idx": int(prob.grp[i]),
                    "poly_chart": poly,
                    "bary": bary,
                    "area_norm": area_norm,
                }
            )

    return out


def bary_to_equilateral_2d(bary: np.ndarray, non_zero_indices: tuple[int, int, int]) -> np.ndarray:
    """Map 4D barycentric coordinates to 2D Cartesian equilateral triangle coordinates."""
    i0, i1, i2 = non_zero_indices
    Va = np.array([0.0, 0.0])
    Vb = np.array([1.0, 0.0])
    Vc = np.array([0.5, np.sqrt(3) / 2.0])

    y0 = bary[:, i0, None]
    y1 = bary[:, i1, None]
    y2 = bary[:, i2, None]

    return y0 * Va + y1 * Vb + y2 * Vc


def get_face_lattice_points(k: int, active_indices: tuple[int, int, int]) -> np.ndarray:
    """Compute 2D Cartesian coordinates of all monomial lattice points on a face."""
    points_bary = []
    for a in range(k + 1):
        for b in range(k - a + 1):
            c = k - a - b
            y = np.zeros(4)
            y[active_indices[0]] = a / k
            y[active_indices[1]] = b / k
            y[active_indices[2]] = c / k
            points_bary.append(y)
    return bary_to_equilateral_2d(np.array(points_bary), active_indices)


def render_cell_polygon(ax: plt.Axes, pts2d: np.ndarray, base_hex: str, is_boundary_crossing: bool):
    """Render a cell polygon with 100% primary fill.

    Boundary-crossing cells get a white hatching overlay.
    """
    import matplotlib.patches as patches

    p_base = patches.Polygon(
        pts2d, closed=True, facecolor=base_hex, edgecolor="black", linewidth=1.2, zorder=3
    )
    ax.add_patch(p_base)

    if is_boundary_crossing:
        p_hatch = patches.Polygon(
            pts2d,
            closed=True,
            facecolor="none",
            edgecolor="white",
            hatch="//",
            linewidth=0.6,
            zorder=4,
        )
        ax.add_patch(p_hatch)
        p_bound = patches.Polygon(
            pts2d, closed=True, fill=False, edgecolor="black", linewidth=1.2, zorder=5
        )
        ax.add_patch(p_bound)


def build_problem(k: int, weights: str = "balanced") -> LaguerreProblem:
    """Laguerre problem at level k on the K3 boundary.

    ``weights="balanced"`` solves the equal-volume problem; ``weights="quadratic"``
    instead imposes the Riemann-flat quadratic potential, for comparison plots.
    """
    prob = LaguerreProblem(n=4, k=k)
    if weights == "quadratic":
        f_sites = (prob.sites**2).sum(axis=1) / (4.0 * k)
        prob.f = f_sites
        prob.theta = f_sites[prob.reps] - f_sites[prob.reps].min()
        prob.evaluate(prob.theta, want_hess=False)
    elif weights == "balanced":
        prob.solve()
    else:
        raise ValueError(f"unknown weights {weights!r}; use 'balanced' or 'quadratic'")
    return prob


def plot_k3_faces_single_k(
    k: int,
    prob: LaguerreProblem | None = None,
    save_path: str | None = None,
    dpi: int = 200,
    weights: str = "balanced",
) -> plt.Figure:
    """Plot the 4 triangular faces of the K3 boundary tetrahedron for level k without text."""
    import matplotlib.pyplot as plt

    if prob is None:
        prob = build_problem(k, weights)

    fig, axes = plt.subplots(2, 2, figsize=(10, 9))
    axes = axes.flatten()

    face_info = [(c, FACE_INFO[c][1]) for c in (3, 2, 1, 0)]

    for ax_idx, (chart_idx, active_indices) in enumerate(face_info):
        ax = axes[ax_idx]
        ax.set_aspect("equal")
        ax.axis("off")

        Va = np.array([0.0, 0.0])
        Vb = np.array([1.0, 0.0])
        Vc = np.array([0.5, np.sqrt(3) / 2.0])
        tri_outer = plt.Polygon(
            [Va, Vb, Vc], fill=False, edgecolor="black", linewidth=2.0, zorder=6
        )
        ax.add_patch(tri_outer)

        polys_data = extract_face_polygons(prob, chart_idx)

        for cell in polys_data:
            bary = cell["bary"]
            pts2d = bary_to_equilateral_2d(bary, active_indices)
            base_hex = STANDARD_PALETTE[cell["orbit_idx"] % len(STANDARD_PALETTE)]
            is_bc = cell["area_norm"] < prob.target - 1e-6
            render_cell_polygon(ax, pts2d, base_hex, is_boundary_crossing=is_bc)

        # Plot lattice points as slightly smaller black dots
        lattice_pts = get_face_lattice_points(k, active_indices)
        ax.plot(lattice_pts[:, 0], lattice_pts[:, 1], "ko", markersize=1.5, zorder=7)

        ax.set_xlim(-0.05, 1.05)
        ax.set_ylim(-0.05, np.sqrt(3) / 2.0 + 0.05)

    plt.tight_layout()

    if save_path:
        os.makedirs(os.path.dirname(os.path.abspath(save_path)), exist_ok=True)
        fig.savefig(save_path, dpi=dpi, bbox_inches="tight")

    return fig


def plot_unfolded_tetrahedron_net(
    k: int,
    prob: LaguerreProblem | None = None,
    save_path: str | None = None,
    dpi: int = 200,
    weights: str = "balanced",
) -> plt.Figure:
    """Plot the full unfolded 2D net of the boundary tetrahedron for level k without text."""
    import matplotlib.patches as patches
    import matplotlib.pyplot as plt

    if prob is None:
        prob = build_problem(k, weights)

    fig, ax = plt.subplots(figsize=(10, 9))
    ax.set_aspect("equal")
    ax.axis("off")

    face_configs = [
        (
            0,
            {0: np.array([0.5, np.sqrt(3) / 2]), 1: np.array([0.0, 0.0]), 2: np.array([1.0, 0.0])},
            (0, 1, 2),
        ),
        (
            3,
            {1: np.array([0.0, 0.0]), 2: np.array([1.0, 0.0]), 3: np.array([0.5, -np.sqrt(3) / 2])},
            (1, 2, 3),
        ),
        (
            1,
            {
                1: np.array([0.0, 0.0]),
                0: np.array([0.5, np.sqrt(3) / 2]),
                3: np.array([-0.5, np.sqrt(3) / 2]),
            },
            (0, 1, 3),
        ),
        (
            2,
            {
                2: np.array([1.0, 0.0]),
                0: np.array([0.5, np.sqrt(3) / 2]),
                3: np.array([1.5, np.sqrt(3) / 2]),
            },
            (0, 2, 3),
        ),
    ]

    for chart_idx, v_dict, active_indices in face_configs:
        polys_data = extract_face_polygons(prob, chart_idx)

        pts_face = [v_dict[idx] for idx in active_indices]
        tri_patch = patches.Polygon(
            pts_face, fill=False, edgecolor="black", linewidth=2.0, linestyle="--", zorder=6
        )
        ax.add_patch(tri_patch)

        for cell in polys_data:
            bary = cell["bary"]
            k0, k1, k2 = active_indices
            pts2d = (
                bary[:, k0, None] * v_dict[k0]
                + bary[:, k1, None] * v_dict[k1]
                + bary[:, k2, None] * v_dict[k2]
            )

            base_hex = STANDARD_PALETTE[cell["orbit_idx"] % len(STANDARD_PALETTE)]
            is_bc = cell["area_norm"] < prob.target - 1e-6

            p_base = patches.Polygon(
                pts2d, closed=True, facecolor=base_hex, edgecolor="black", linewidth=1.2, zorder=3
            )
            ax.add_patch(p_base)

            if is_bc:
                p_hatch = patches.Polygon(
                    pts2d,
                    closed=True,
                    facecolor="none",
                    edgecolor="white",
                    hatch="//",
                    linewidth=0.6,
                    zorder=4,
                )
                ax.add_patch(p_hatch)
                p_bound = patches.Polygon(
                    pts2d, closed=True, fill=False, edgecolor="black", linewidth=1.2, zorder=5
                )
                ax.add_patch(p_bound)

        points_bary = []
        for a in range(k + 1):
            for b in range(k - a + 1):
                c = k - a - b
                y = np.zeros(4)
                y[active_indices[0]] = a / k
                y[active_indices[1]] = b / k
                y[active_indices[2]] = c / k
                points_bary.append(y)
        points_bary = np.array(points_bary)
        lat_pts2d = (
            points_bary[:, active_indices[0], None] * v_dict[active_indices[0]]
            + points_bary[:, active_indices[1], None] * v_dict[active_indices[1]]
            + points_bary[:, active_indices[2], None] * v_dict[active_indices[2]]
        )

        ax.plot(lat_pts2d[:, 0], lat_pts2d[:, 1], "ko", markersize=1.5, zorder=7)

    ax.set_xlim(-0.6, 1.6)
    ax.set_ylim(-np.sqrt(3) / 2 - 0.1, np.sqrt(3) / 2 + 0.1)

    plt.tight_layout()

    if save_path:
        os.makedirs(os.path.dirname(os.path.abspath(save_path)), exist_ok=True)
        fig.savefig(save_path, dpi=dpi, bbox_inches="tight")

    return fig


def plot_comparison_multi_k(
    ks: Sequence[int] = (1, 2, 3, 4),
    save_path: str | None = None,
    weights: str = "balanced",
    dpi: int = 200,
) -> plt.Figure:
    """Plot a comparison of face F_3 for k = 1, 2, 3, 4 without text."""
    import matplotlib.pyplot as plt

    fig, axes = plt.subplots(2, 2, figsize=(10, 9))
    axes = axes.flatten()

    for idx, k in enumerate(ks):
        ax = axes[idx]
        ax.set_aspect("equal")
        ax.axis("off")

        prob = build_problem(k, weights)

        chart_idx = 0
        active_indices = FACE_INFO[chart_idx][1]

        Va = np.array([0.0, 0.0])
        Vb = np.array([1.0, 0.0])
        Vc = np.array([0.5, np.sqrt(3) / 2.0])

        tri_outer = plt.Polygon(
            [Va, Vb, Vc], fill=False, edgecolor="black", linewidth=2.0, zorder=6
        )
        ax.add_patch(tri_outer)

        polys_data = extract_face_polygons(prob, chart_idx)

        for cell in polys_data:
            bary = cell["bary"]
            pts2d = bary_to_equilateral_2d(bary, active_indices)
            base_hex = STANDARD_PALETTE[cell["orbit_idx"] % len(STANDARD_PALETTE)]
            is_bc = cell["area_norm"] < prob.target - 1e-6
            render_cell_polygon(ax, pts2d, base_hex, is_boundary_crossing=is_bc)

        lattice_pts = get_face_lattice_points(k, active_indices)
        ax.plot(lattice_pts[:, 0], lattice_pts[:, 1], "ko", markersize=1.5, zorder=7)

        ax.set_xlim(-0.05, 1.05)
        ax.set_ylim(-0.05, np.sqrt(3) / 2.0 + 0.05)

    plt.tight_layout()

    if save_path:
        os.makedirs(os.path.dirname(os.path.abspath(save_path)), exist_ok=True)
        fig.savefig(save_path, dpi=dpi, bbox_inches="tight")

    return fig


def _sfx(weights: str) -> str:
    return "" if weights == "balanced" else f"_{weights}"


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k", type=int, default=None, help="Plot single k (e.g. 1, 2, 3, 4)")
    parser.add_argument(
        "--all-k", action="store_true", help="Generate plots for k=1,2,3,4 and comparison"
    )
    parser.add_argument("--out-dir", default=str(FIGURES), help="Output directory for figure files")
    parser.add_argument(
        "--weights",
        default="balanced",
        choices=["balanced", "quadratic"],
        help="equal-volume solution, or the Riemann-flat quadratic potential",
    )
    args = parser.parse_args()

    os.makedirs(args.out_dir, exist_ok=True)

    if args.k is not None:
        p1 = os.path.join(args.out_dir, f"k3_faces{_sfx(args.weights)}_k{args.k}.png")
        p2 = os.path.join(args.out_dir, f"k3_net{_sfx(args.weights)}_k{args.k}.png")
        print(f"Generating 4-face plot for k={args.k} -> {p1}")
        plot_k3_faces_single_k(args.k, save_path=p1, weights=args.weights)
        print(f"Generating unfolded net plot for k={args.k} -> {p2}")
        plot_unfolded_tetrahedron_net(args.k, save_path=p2, weights=args.weights)
    else:
        for k in range(1, 5):
            p1 = os.path.join(args.out_dir, f"k3_faces{_sfx(args.weights)}_k{k}.png")
            p2 = os.path.join(args.out_dir, f"k3_net{_sfx(args.weights)}_k{k}.png")
            print(f"Generating plots for k={k}...")
            plot_k3_faces_single_k(k, save_path=p1, weights=args.weights)
            plot_unfolded_tetrahedron_net(k, save_path=p2, weights=args.weights)

        p_comp = os.path.join(
            args.out_dir, f"k3_partition_comparison{_sfx(args.weights)}_k1_to_4.png"
        )
        print(f"Generating multi-k comparison plot -> {p_comp}")
        plot_comparison_multi_k([1, 2, 3, 4], save_path=p_comp)

    print("Done! All figures generated successfully.")


if __name__ == "__main__":
    main()
