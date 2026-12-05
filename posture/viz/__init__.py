"""Visualisation: K3 face/net figures (matplotlib) and TikZ export.

matplotlib is an optional extra and is imported lazily inside the plotting
functions, so importing this package works without it.
"""

from __future__ import annotations

from . import k3, tikz
from .k3 import (
    FACE_INFO,
    STANDARD_PALETTE,
    bary_to_equilateral_2d,
    build_problem,
    extract_face_polygons,
    get_face_lattice_points,
    plot_comparison_multi_k,
    plot_k3_faces_single_k,
    plot_unfolded_tetrahedron_net,
)
from .tikz import export_k3_face_tikz, export_k3_face_tikz_file

__all__ = [
    "FACE_INFO",
    "STANDARD_PALETTE",
    "bary_to_equilateral_2d",
    "build_problem",
    "export_k3_face_tikz",
    "export_k3_face_tikz_file",
    "extract_face_polygons",
    "get_face_lattice_points",
    "k3",
    "plot_comparison_multi_k",
    "plot_k3_faces_single_k",
    "plot_unfolded_tetrahedron_net",
    "tikz",
]
