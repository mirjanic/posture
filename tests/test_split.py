"""The facet-split solver: same weights as the global problem, exact where that is.

The facet rule splits the equal-volume problem into one flat problem on the
facet {y_0 = 0} with sites D_0 = {alpha_0 = max}; these tests pin that the split
solution is the global one, that the vectorised d = 2 cell backend agrees with
the per-cell routine, and that a warm-started ladder reproduces a stored table.
"""

from __future__ import annotations

import csv
import dataclasses
import os

import numpy as np
import pytest

from posture.core.cells import cell_2d, laguerre_cell, power_cells, power_cells_2d
from posture.reference import torus_floor_law
from posture.solver.laguerre import LaguerreProblem
from posture.solver.split import SplitProblem, solve_split

TABLE_N4 = os.path.join(os.path.dirname(__file__), "..", "tables", "exponents_n4.csv")


@pytest.mark.parametrize(("n", "k"), [(3, 6), (3, 9), (4, 3), (4, 5), (4, 7), (5, 3), (5, 4)])
def test_split_equals_global(n, k):
    S = SplitProblem(n, k).solve()
    G = LaguerreProblem(n, k).solve(tol=1e-11)
    assert S.residual < 1e-9
    assert S.keys == G.skel.keys
    assert np.abs(S.theta - G.theta).max() < 1e-9
    # the full cell volume of every orbit is Vol(B)/N
    assert np.abs(S.volumes - n / S.N).max() < 1e-9 * n / S.N


@pytest.mark.parametrize("k", [4, 7, 10, 13])
def test_split_floor_law(k):
    S = SplitProblem(3, k).solve()
    for a, f in zip(S.sites, S.f, strict=True):
        assert abs(f - torus_floor_law(a, k)) < 1e-9, (k, a, f)


@pytest.mark.parametrize("perturb", [0.0, 0.05])
def test_power_cells_2d_matches_cell_2d(perturb):
    S = SplitProblem(4, 10).solve()
    f = S.theta[S.d0_grp] + perturb * np.random.default_rng(0).standard_normal(len(S.d0_grp))
    vol, integ, W = power_cells_2d(S.chart, f)
    assert W is not None
    W = W.toarray()
    for i in range(len(f)):
        v, ig, hs = cell_2d(S.chart, f, i, True, fold_walls=False)
        assert abs(vol[i] - v) < 1e-12
        assert abs(integ[i] - ig) < 1e-12
        row = np.zeros(len(f))
        for j, w in (hs or {}).items():
            row[j] += w
        assert np.abs(W[i] - row).max() < 1e-12
    assert abs(vol.sum() - S.chart.weight / 2) < 1e-12  # the facet has volume 1


def test_candidate_path_matches_full_scan():
    S = SplitProblem(4, 9).solve()
    f = S.theta[S.d0_grp] + 0.03 * np.random.default_rng(1).standard_normal(len(S.d0_grp))
    everyone = np.arange(len(f))
    for i in range(len(f)):
        a = cell_2d(S.chart, f, i, True, fold_walls=False)
        b = cell_2d(S.chart, f, i, True, candidates=everyone, fold_walls=False)
        assert abs(a[0] - b[0]) < 1e-13
        assert abs(a[1] - b[1]) < 1e-13
        assert set(a[2] or {}) == set(b[2] or {})


@pytest.mark.parametrize("perturb", [0.0, 0.03])
def test_power_cells_d3_matches_full_scan(perturb):
    # the triangulation neighbours are every constraint that can cut a cell
    S = SplitProblem(5, 6).solve()
    f = S.theta[S.d0_grp] + perturb * np.random.default_rng(2).standard_normal(len(S.d0_grp))
    vol, integ, W = power_cells(S.chart, f)
    assert W is not None
    W = W.toarray()
    ref = dataclasses.replace(S.chart)  # fresh caches: no shared interior points
    for i in range(len(f)):
        v, ig, hs = laguerre_cell(ref, f, i, True, fold_walls=False)
        assert abs(vol[i] - v) < 1e-12
        assert abs(integ[i] - ig) < 1e-12
        row = np.zeros(len(f))
        for j, w in (hs or {}).items():
            row[j] += w
        assert np.abs(W[i] - row).max() < 1e-12
    assert abs(vol.sum() - S.chart.weight / 6) < 1e-12  # the facet has volume 1


def test_ladder_reproduces_stored_table():
    if not os.path.exists(TABLE_N4):
        pytest.skip("tables/exponents_n4.csv not present")
    k = 40
    ref = {}
    with open(TABLE_N4) as fh:
        for r in csv.DictReader(fh):
            if int(r["k"]) == k:
                ref[tuple(int(v) for v in r["alpha"].split())] = float(r["f"])
    S = solve_split(4, k)
    f = np.array([ref[tuple(int(x) for x in a)] for a in S.sites])
    assert S.residual < 1e-9
    assert np.abs(S.f - (f - f.min())).max() < 1e-6
