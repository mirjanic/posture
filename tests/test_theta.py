"""The theta derivation of the torus exponents."""

from fractions import Fraction

import pytest

from posture.exact.theta import (
    allowed_sites,
    floor_law,
    gauge_constant,
    norm_exponent,
    theta_exponent,
)


@pytest.mark.parametrize("k", range(1, 13))
def test_theta_reproduces_the_floor_law(k):
    """The exponents follow from theta asymptotics, with no lattice solve."""
    for a in allowed_sites(k):
        assert theta_exponent(a) == floor_law(a)


@pytest.mark.parametrize("k", range(1, 13))
def test_gauge_constant_is_the_vertex_value(k):
    assert gauge_constant(k) == Fraction(k * k // 4, k)


def test_allowed_norm_exponent_is_ab_over_k():
    """M_alpha = ab/(9k): one pair survives and its difference lies in 1/3 + Z."""
    for k in range(1, 10):
        for a in allowed_sites(k):
            x, y = sorted(a)[1:]
            assert norm_exponent(a) == Fraction(x * y, k)


def test_defining_relation_fixes_a_forbidden_norm():
    """z_1 z_2 z_3^{k-2} = z_3^k/(3 psi) + ..., so || . ||^2 has exponent 2."""
    for k in range(5, 10):
        assert norm_exponent((1, 1, k - 2)) == 2


@pytest.mark.parametrize("k", range(1, 40))
def test_closed_form_matches_brute_force(k):
    """I(gamma) = e2 + 3 p2 over every monomial, allowed or forbidden."""
    from posture.exact.theta import lattice_min, lattice_min_closed

    for a in range(k + 1):
        for b in range(k + 1 - a):
            g = (a, b, k - a - b)
            assert lattice_min(g) == lattice_min_closed(g)


def test_floor_law_at_large_k():
    from posture.exact.theta import lattice_min_closed

    for k in (500, 5000, 50000):
        for a in (0, 1, k // 3, k // 2, k - 1, k):
            g = (a, k - a, 0)
            f = Fraction(k * k // 4 - lattice_min_closed(g), k)
            assert f == Fraction((a - (k - a)) ** 2 // 4, k)


@pytest.mark.parametrize("k", range(2, 12))
def test_tate_matches_entries_only_on_the_allowed_diagonal(k):
    """c_0 - g is the entry for basis elements, and only for those.

    Balanced-metric data at k = 3 gives 0, -2/3, -1, -5/3, -8/3; the last two
    are forbidden and follow torus_exponent, not the continuation of c_0 - g.
    """
    from posture.analysis.offdiagonal import torus_exponent
    from posture.exact.theta import allowed_sites, theta_exponent

    for a in allowed_sites(k):
        assert torus_exponent(k, a, a) == theta_exponent(a)


def test_forbidden_diagonal_follows_the_reduction_rule():
    from posture.analysis.offdiagonal import torus_exponent

    assert torus_exponent(3, (1, 1, 1), (1, 1, 1)) == Fraction(8, 3)
    assert torus_exponent(3, (0, 0, 3), (1, 1, 1)) == Fraction(5, 3)
    assert torus_exponent(3, (0, 1, 2), (1, 2, 0)) == Fraction(1)
    assert torus_exponent(3, (0, 0, 3), (0, 0, 3)) == Fraction(2, 3)
    assert torus_exponent(3, (0, 1, 2), (0, 1, 2)) == Fraction(0)
