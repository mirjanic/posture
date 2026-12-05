"""Walls sitting on a chart boundary must be counted.

The cell routines clip to a chart and drop the clipped edge, so a wall lying
where two facets of dSigma^{n-1} meet went unrecorded. On the torus the effect
is exact and predictable: cells have length vol(B)/N = 3/k, so at odd k a wall
falls on every vertex of dSigma^2 and tr L is short by 3.
"""

from __future__ import annotations

import math

import pytest

from posture.solver.laguerre import LaguerreProblem

LOG2 = math.log(2.0)


def _analytic_trace(P, f):
    """tr L as the cell routines report it, i.e. without boundary walls."""
    total = 0.0
    for i in range(P.N):
        for chart in P.skel.charts:
            _, _, hs = P._cell(chart, f, i, True)
            if hs:
                total += sum(hs.values())
    return total


@pytest.mark.parametrize("k", [2, 3, 4, 5, 6, 7, 8])
def test_torus_trace_is_N(k):
    """On the torus every cell is an arc, so N cells meet in N walls of slope 2."""
    P = LaguerreProblem(3, k)
    P.solve(tol=1e-13)
    assert P.trace_L() == pytest.approx(P.N, abs=1e-6)


@pytest.mark.parametrize("k", [3, 5, 7])
def test_odd_k_has_three_boundary_walls(k):
    """At odd k a wall lands on each of the three vertices, and is missed."""
    P = LaguerreProblem(3, k)
    P.solve(tol=1e-13)
    f = P.theta[P.grp]
    assert len(P.boundary_walls(f)) == 3
    assert _analytic_trace(P, f) == pytest.approx(P.N - 3, abs=1e-6)


@pytest.mark.parametrize("k", [2, 4, 6, 8])
def test_even_k_has_none(k):
    P = LaguerreProblem(3, k)
    P.solve(tol=1e-13)
    f = P.theta[P.grp]
    assert P.boundary_walls(f) == []
    assert _analytic_trace(P, f) == pytest.approx(P.N, abs=1e-6)


@pytest.mark.parametrize(("k", "expected_C"), [(3, 18.7150), (4, 33.2711), (5, 51.9860)])
def test_sigma_constant_from_trace(k, expected_C):
    """C = N log2 tr L / vol B must reproduce the quadrature value."""
    P = LaguerreProblem(3, k)
    P.solve(tol=1e-13)
    C = P.N * LOG2 * P.trace_L() / P.skel.volB
    assert pytest.approx(expected_C, rel=1e-4) == C
    assert pytest.approx(P.N**2 * LOG2 / 3.0, rel=1e-9) == C


@pytest.mark.slow
@pytest.mark.parametrize(("k", "expected_C"), [(2, 31.424), (3, 93.534), (4, 196.485)])
def test_k3_surface_trace_matches_quadrature(k, expected_C):
    """d = 2 goes through the volume-difference route; check it against quadrature."""
    P = LaguerreProblem(4, k)
    P.solve(tol=1e-12)
    C = P.N * LOG2 * P.trace_L() / P.skel.volB
    assert pytest.approx(expected_C, rel=1e-2) == C


def test_n5_solves_through_qhull_degeneracies():
    """d = 3 cells: a sliver can pass the Chebyshev guard and still be rejected
    by Qhull, which wants the interior point CLEARLY inside.  At n = 5, k = 9
    that fires twice in 7650 cell evaluations, all of them transients of the
    optimisation.  Reporting them degenerate lets the solve finish; before the
    fix it raised QhullError."""
    import numpy as np

    P = LaguerreProblem(5, 9).solve(tol=1e-10)
    v = np.asarray(P.volumes)
    assert len(P.sites) == 645
    assert np.abs(v / v.mean() - 1).max() < 1e-9
