"""Tests for the continuum-limit diagnostics."""

import numpy as np
import pytest

from posture.analysis.transport import facet_images, self_duality
from posture.solver.laguerre import LaguerreProblem


@pytest.mark.parametrize(("n", "k"), [(3, 4), (3, 7), (4, 3), (4, 5)])
def test_facet_rule_is_exact(n, k):
    """No site on facet j owns any part of facet j -- Lemma (facet rule).

    The proof exchanges coordinates i and j, which fixes f by S_n-symmetry and
    strictly lowers the objective, so this is zero identically rather than to a
    tolerance.
    """
    P = LaguerreProblem(n, k).solve(tol=1e-10)
    assert facet_images(P)["same_facet"] == 0.0


@pytest.mark.parametrize("k", [4, 6, 8])
def test_torus_self_duality_is_exact(k):
    """On the torus F + G is constant to machine precision, at c0 = floor(k^2/4)/k^2."""
    P = LaguerreProblem(3, k).solve(tol=1e-12)
    d = self_duality(P)
    assert d["duality_spread"] < 1e-9
    assert d["c0"] == pytest.approx((k * k // 4) / k**2, abs=1e-9)
    assert d["c0"] == pytest.approx(d["f_vertex"], abs=1e-9)


def test_interior_fraction_grows_with_k():
    """The wall-supported area is the null set of the theorem; it decays as O(1/k)."""
    fr = [facet_images(LaguerreProblem(4, k).solve(tol=1e-10))["interior_frac"] for k in (4, 8, 12)]
    assert fr == sorted(fr)
    assert fr[-1] > 0.7


def test_ensure_ranks_covers_every_site():
    P = LaguerreProblem(4, 3)
    P.ensure_ranks(range(P.N))
    for chart in P.skel.charts:
        ranks = P.rank_cache.for_chart(chart)
        assert set(range(P.N)) <= set(ranks)
        assert np.array_equal(np.sort(ranks[0]), np.arange(P.N))
