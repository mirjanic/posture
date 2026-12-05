"""Unit and regression tests for the posture.viz modules."""

import os

import numpy as np

from posture.solver.laguerre import LaguerreProblem
from posture.viz.k3 import (
    bary_to_equilateral_2d,
    extract_face_polygons,
    plot_comparison_multi_k,
    plot_k3_faces_single_k,
    plot_unfolded_tetrahedron_net,
)


def test_extract_face_polygons_counts_and_areas():
    """Verify cell counts and total normalized face area sum for k=1..4."""
    expected_counts = {1: 1, 2: 4, 3: 7, 4: 10}

    for k, exp_cnt in expected_counts.items():
        prob = LaguerreProblem(n=4, k=k)
        prob.solve()

        for chart_idx in range(4):
            polys = extract_face_polygons(prob, chart_idx)
            assert len(polys) == exp_cnt, (
                f"k={k}, chart={chart_idx}: expected {exp_cnt} cells, got {len(polys)}"
            )

            total_area = sum(cell["area_norm"] for cell in polys)
            assert abs(total_area - 1.0) < 1e-6, (
                f"k={k}, chart={chart_idx}: face area sum {total_area} != 1.0"
            )


def test_bary_to_equilateral_2d():
    """Verify barycentric to 2D Cartesian triangle mapping."""
    bary_vertices = np.array(
        [
            [0.0, 1.0, 0.0, 0.0],
            [0.0, 0.0, 1.0, 0.0],
            [0.0, 0.0, 0.0, 1.0],
        ]
    )
    active_indices = (1, 2, 3)  # face y0=0
    pts2d = bary_to_equilateral_2d(bary_vertices, active_indices)

    assert pts2d.shape == (3, 2)
    assert np.allclose(pts2d[0], [0.0, 0.0])
    assert np.allclose(pts2d[1], [1.0, 0.0])
    assert np.allclose(pts2d[2], [0.5, np.sqrt(3) / 2.0])


def test_plot_generation(tmp_path):
    """Test generating and saving all plot types for k=2."""
    prob = LaguerreProblem(n=4, k=2)
    prob.solve()

    p_faces = os.path.join(tmp_path, "k3_faces_k2.png")
    fig1 = plot_k3_faces_single_k(2, prob=prob, save_path=p_faces)
    assert os.path.exists(p_faces)
    assert fig1 is not None

    p_net = os.path.join(tmp_path, "k3_net_k2.png")
    fig2 = plot_unfolded_tetrahedron_net(2, prob=prob, save_path=p_net)
    assert os.path.exists(p_net)
    assert fig2 is not None

    p_comp = os.path.join(tmp_path, "k3_comp.png")
    fig3 = plot_comparison_multi_k([1, 2], save_path=p_comp)
    assert os.path.exists(p_comp)
    assert fig3 is not None


def test_boundary_crossing_by_area():
    """Verify that boundary-crossing cells are correctly identified by area < target."""
    prob = LaguerreProblem(n=4, k=2)
    prob.solve()
    polys = extract_face_polygons(prob, chart_idx=0)
    bc_flags = [c["area_norm"] < prob.target - 1e-6 for c in polys]
    # At k=2, face 0 has 1 contained center cell and 3 boundary crossing cells
    assert sum(bc_flags) == 3


def test_tikz_export_generation(tmp_path):
    """Test TikZ code generation and file export."""
    from posture.viz.tikz import export_k3_face_tikz, export_k3_face_tikz_file

    tikz_str = export_k3_face_tikz(k=2, chart_idx=0, standalone=True)
    assert "\\begin{tikzpicture}" in tikz_str
    assert "\\definecolor{orbit0}" in tikz_str
    assert "latticedot" in tikz_str
    assert "crossingpattern" in tikz_str

    out_tex = os.path.join(tmp_path, "k3_face_k2.tex")
    export_k3_face_tikz_file(k=2, save_path=out_tex)
    assert os.path.exists(out_tex)
    with open(out_tex) as fh:
        content = fh.read()
    assert "\\documentclass{standalone}" in content
