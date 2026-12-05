"""The chamber solver: one site per orbit, same weights as the split problem.

Pins that the orbit keys come out in the solvers' order without enumerating the
sites, that the vectorised clipped cells agree with the per-cell routines (volumes,
envelope integrals and interface measures, at the solution and far from it), that
the chamber solution is the split one, and that the warm start from the two levels
below lands in the basin of the Newton step.
"""

from __future__ import annotations

import dataclasses
import logging

import numpy as np
import pytest

from posture.core.cells import clipped_cells, lower_envelope_1d, power_cells
from posture.core.monomials import allowed_sites, orbit_key, orbit_keys
from posture.solver.chamber import ChamberProblem, solve_chamber
from posture.solver.split import SplitProblem


@pytest.mark.parametrize("n", [3, 4, 5, 6])
def test_orbit_keys_match_enumeration(n):
    for k in range(1, 13):
        ref = sorted({orbit_key(a) for a in allowed_sites(n, k)})
        assert [tuple(int(x) for x in r) for r in orbit_keys(n, k)] == ref


def test_lower_envelope_1d_brute_force():
    rng = np.random.default_rng(0)
    s = np.linspace(0.0, 1.0, 4001)
    for _ in range(50):
        a, m = rng.standard_normal(40), 3 * rng.standard_normal(40)
        st, lo, hi = lower_envelope_1d(a, m)
        assert lo[0] == 0.0
        assert hi[-1] == 1.0
        assert np.allclose(lo[1:], hi[:-1])
        own = st[np.minimum(np.searchsorted(hi, s), len(st) - 1)]
        env = (a[None, :] + s[:, None] * m[None, :]).min(axis=1)
        assert np.abs(a[own] + s * m[own] - env).max() < 1e-12


@pytest.mark.parametrize(("n", "k"), [(4, 12), (4, 40), (5, 8), (5, 16), (5, 24)])
@pytest.mark.parametrize("perturb", [0.0, 0.1, 1.0])
def test_clipped_cells_match_per_cell(n, k, perturb):
    logging.disable(logging.WARNING)  # the per-cell Qhull path logs its fallbacks
    try:
        P = ChamberProblem(n, k)
        theta = SplitProblem(n, k).solve().theta
        rng = np.random.default_rng(k)
        th = theta + perturb * (P.chi / k) * rng.standard_normal(P.M)
        v1, i1, W1 = power_cells(dataclasses.replace(P.chart), th)
        v2, i2, W2 = clipped_cells(dataclasses.replace(P.chart), th)
    finally:
        logging.disable(logging.NOTSET)
    assert W1 is not None
    assert W2 is not None
    assert np.abs(v1 - v2).max() < 1e-13 * max(1.0, float(v1.max()) / float(P.target.min()))
    assert np.abs(i1 - i2).max() < 1e-12
    assert abs(W1 - W2).max() < 1e-12
    # the cells tile the chamber, which has volume 1/(n-1)! of a facet
    assert abs(v2.sum() - 1.0 / np.prod(np.arange(1, n))) < 1e-14


def test_triangulation_reuse_is_exact():
    """A reused triangulation gives the same cells as a fresh Qhull one."""
    P = ChamberProblem(5, 14)
    theta = SplitProblem(5, 14).solve().theta
    chart = dataclasses.replace(P.chart)
    clipped_cells(chart, theta)  # caches the triangulation
    th = theta + 1e-6 * np.random.default_rng(3).standard_normal(P.M)
    va, _, Wa = clipped_cells(chart, th)  # reuses it (no flip at this distance)
    vb, _, Wb = clipped_cells(dataclasses.replace(P.chart), th)
    assert Wa is not None
    assert Wb is not None
    assert np.abs(va - vb).max() < 1e-15
    assert abs(Wa - Wb).max() < 1e-13


@pytest.mark.parametrize("perturb", [0.0, 0.1])
def test_face_fan_chunk_boundaries_preserve_all_results(monkeypatch, perturb):
    """Tiny chunks preserve volumes, integrals and every sparse interface entry."""
    import posture.core.cells as cells

    problem = ChamberProblem(5, 16)
    theta = SplitProblem(5, 16).solve().theta
    theta += perturb * (problem.chi / 16) * np.random.default_rng(27).standard_normal(problem.M)
    reference = clipped_cells(problem.chart, theta)
    monkeypatch.setattr(cells, "_FACE_FAN_CHUNK_ROWS", 3)
    chunked = clipped_cells(problem.chart, theta)
    assert np.array_equal(reference[0], chunked[0])
    assert np.array_equal(reference[1], chunked[1])
    assert reference[2] is not None
    assert chunked[2] is not None
    assert np.array_equal(reference[2].indptr, chunked[2].indptr)
    assert np.array_equal(reference[2].indices, chunked[2].indices)
    assert np.array_equal(reference[2].data, chunked[2].data)


@pytest.mark.parametrize(("n", "k"), [(4, 7), (4, 23), (4, 41), (5, 9), (5, 17)])
def test_chamber_equals_split(n, k):
    C = solve_chamber(n, k)
    S = SplitProblem(n, k).solve()
    assert C.keys == [tuple(int(x) for x in ky) for ky in S.keys]
    assert C.residual < 1e-10
    assert np.abs(C.theta - S.theta).max() < 1e-10
    # the full cell volume of every orbit is Vol(B)/N
    assert np.abs(C.volumes - n / C.N).max() < 1e-9 * n / C.N


@pytest.mark.parametrize(("n", "k"), [(4, 90), (5, 30)])
def test_warm_start_from_two_levels_below(n, k):
    lo = solve_chamber(n, k - 2)
    mid = ChamberProblem(n, k - 1)
    mid.solve(theta0=mid.warm_start([lo.level()]))
    P = ChamberProblem(n, k)
    th0 = P.warm_start([mid.level(), lo.level()])
    _, _, _, v = P.evaluate(th0, want_hess=False)
    assert np.min(v / P.target) > 0.8  # no empty cell: pure Newton from the start
    P.solve(theta0=th0)
    assert P.residual < 1e-10
    assert P.iterations <= 4
