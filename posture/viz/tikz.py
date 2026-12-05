r"""Export equal-volume Laguerre partitions on a K3 boundary tetrahedron face to TikZ for LaTeX.

Features:
- Standard Blue -> Orange -> Green -> Red color palette
  (\definecolor{orbit0}{HTML}{1F77B4}, etc.)
- Monomial lattice points displayed as slightly smaller crisp black dots
  (\fill[black] (...) circle (0.7pt);)
- Boundary-crossing cells (area < target) rendered in 100% primary orbit color
  + white hatching overlay (\fill[crossingpattern] ...)
- Contained cells (area == target) rendered in solid 100% primary orbit color
- Single face output (no text in figures)

Pure string generation: no matplotlib needed, only numpy and the cell
geometry of `posture.viz.k3`.
"""

from __future__ import annotations

import argparse
import os
from collections.abc import Sequence

import numpy as np

from ..paths import FIGURES
from ..solver.laguerre import LaguerreProblem
from .k3 import (
    FACE_INFO,
    STANDARD_PALETTE,
    bary_to_equilateral_2d,
    extract_face_polygons,
    get_face_lattice_points,
)

__all__ = ["export_k3_face_tikz", "export_k3_face_tikz_file"]


def export_k3_face_tikz(
    k: int,
    chart_idx: int = 0,
    prob: LaguerreProblem | None = None,
    palette_hex: Sequence[str] | None = None,
    hatch_pattern: str = "north east lines",
    dot_size: float = 0.7,
    scale: float = 4.0,
    standalone: bool = True,
) -> str:
    """Generate clean TikZ code for a single face equal-volume Laguerre cell partition without text.

    Parameters
    ----------
    k : int
        Degree k (e.g. 1, 2, 3, 4).
    chart_idx : int
        Face index: 0 -> F_3 (y_3=0), 1 -> F_2 (y_2=0), 2 -> F_1 (y_1=0), 3 -> F_0 (y_0=0).
    prob : LaguerreProblem, optional
        Pre-solved Laguerre problem instance.
    palette_hex : list of str, optional
        Hex color strings for each orbit. Defaults to STANDARD_PALETTE.
    hatch_pattern : str
        TikZ pattern for boundary-crossing cells (default 'north east lines').
    dot_size : float
        Radius of black lattice dots in pt (default 0.7pt).
    scale : float
        TikZ scale factor (default 4.0).
    standalone : bool
        If True, wraps output in standalone document class with preambles.

    Returns
    -------
    str
        TikZ LaTeX string.
    """
    if prob is None:
        prob = LaguerreProblem(n=4, k=k)
        prob.solve()

    if palette_hex is None:
        palette_hex = [c.lstrip("#") for c in STANDARD_PALETTE]
    else:
        palette_hex = [c.lstrip("#") for c in palette_hex]

    face_label, active_indices = FACE_INFO[chart_idx]
    polys_data = extract_face_polygons(prob, chart_idx)

    lines = []
    lines.append("% " + "=" * 70)
    lines.append(f"% TikZ export for Equal-Volume Laguerre Partition (K3 Face {face_label}, k={k})")
    lines.append(
        "% Standard Blue->Orange->Green->Red palette, white hatching overlay on "
        "boundary-crossing cells, black lattice dots, no text"
    )
    lines.append("% " + "=" * 70)

    if standalone:
        lines.append("\\documentclass{standalone}")
        lines.append("\\usepackage{tikz}")
        lines.append("\\usepackage{xcolor}")
        lines.append("\\usetikzlibrary{patterns}")
        lines.append("")

    lines.append("% --- Standard Blue -> Orange -> Green -> Red Color Palette ---")
    for i in range(prob.M):
        hex_c = palette_hex[i % len(palette_hex)]
        lines.append(f"\\definecolor{{orbit{i}}}{{HTML}}{{{hex_c}}}")

    lines.append("")
    if standalone:
        lines.append("\\begin{document}")

    lines.append(f"\\begin{{tikzpicture}}[scale={scale:.1f}]")
    lines.append("  % Style definitions")
    lines.append("  \\tikzset{")
    lines.append("    facetboundary/.style={line width=1.5pt, draw=black},")
    lines.append("    cellboundary/.style={line width=0.8pt, draw=black},")
    lines.append("    latticedot/.style={fill=black, draw=none},")
    lines.append(f"    crossingpattern/.style={{pattern={hatch_pattern}, pattern color=white}}")
    lines.append("  }")
    lines.append("")

    # Outer triangle face boundary
    lines.append("  % Outer triangular face boundary")
    lines.append(f"  \\draw[facetboundary] (0,0) -- (1,0) -- (0.5,{np.sqrt(3) / 2:.6f}) -- cycle;")
    lines.append("")

    lines.append("  % Laguerre cell polygons (Base fill: 100% primary orbit color;")
    lines.append("  % Overlay: white hatching ONLY for boundary-crossing cells)")
    for cell in polys_data:
        orb_idx = cell["orbit_idx"]
        bary = cell["bary"]
        pts = bary_to_equilateral_2d(bary, active_indices)
        pts_str = " -- ".join(f"({p[0]:.4f},{p[1]:.4f})" for p in pts)

        is_bc = cell["area_norm"] < prob.target - 1e-6
        site_tuple = tuple(int(a) for a in cell["site"])
        tag = " [BOUNDARY CROSSING]" if is_bc else " [CONTAINED]"

        lines.append(f"  % Site {site_tuple}, Orbit {orb_idx}{tag}")
        lines.append(f"  \\fill[orbit{orb_idx}] {pts_str} -- cycle;")

        if is_bc:
            lines.append(f"  \\fill[crossingpattern] {pts_str} -- cycle;")

        lines.append(f"  \\draw[cellboundary] {pts_str} -- cycle;")

    lines.append("")
    lines.append("  % Monomial lattice points (black dots)")
    lat_pts = get_face_lattice_points(k, active_indices)
    lines.extend(
        f"  \\fill[latticedot] ({p[0]:.4f},{p[1]:.4f}) circle ({dot_size:.1f}pt);" for p in lat_pts
    )

    lines.append("")
    lines.append("\\end{tikzpicture}")

    if standalone:
        lines.append("\\end{document}")

    return "\n".join(lines)


def export_k3_face_tikz_file(k: int, save_path: str, chart_idx: int = 0, **kwargs):
    """Generate TikZ export and save to a .tex file."""
    code = export_k3_face_tikz(k=k, chart_idx=chart_idx, **kwargs)
    os.makedirs(os.path.dirname(os.path.abspath(save_path)), exist_ok=True)
    with open(save_path, "w") as fh:
        fh.write(code)
    return save_path


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--k", type=int, default=2, help="Degree k (default 2)")
    parser.add_argument("--face", type=int, default=0, help="Chart/Face index 0..3 (default 0)")
    parser.add_argument(
        "--out",
        default=str(FIGURES / "k3_face_partition.tex"),
        help="Output .tex path",
    )
    parser.add_argument("--scale", type=float, default=4.0, help="TikZ scale (default 4.0)")
    parser.add_argument(
        "--snippet", action="store_true", help="Generate snippet instead of standalone document"
    )
    args = parser.parse_args()

    export_k3_face_tikz_file(
        k=args.k,
        save_path=args.out,
        chart_idx=args.face,
        scale=args.scale,
        standalone=not args.snippet,
    )
    print(f"Successfully exported TikZ file for k={args.k}, face={args.face} -> {args.out}")


if __name__ == "__main__":
    main()
