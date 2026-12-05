"""The general pencil algorithm: sum z_i^n - c prod z + extra."""

from fractions import Fraction
from typing import cast

import pytest

from posture.analysis.offdiagonal import torus_exponent, torus_prefactor
from posture.analysis.reduction import dwork_pencil, entry, reduce_section


def _pa(a, b):
    return torus_exponent(sum(a), a, b)


def _am(a, b):
    return Fraction(cast("Fraction | float", torus_prefactor(sum(a), a, b)))


@pytest.mark.parametrize(
    ("g", "d", "phi", "amp"),
    [
        ((1, 1, 1), (1, 1, 1), Fraction(8, 3), 3),
        ((0, 0, 3), (1, 1, 1), Fraction(5, 3), 1),
        ((0, 1, 2), (1, 2, 0), Fraction(1), 1),
        ((0, 0, 3), (0, 0, 3), Fraction(2, 3), 1),
    ],
)
def test_pure_dwork_is_reproduced(g, d, phi, amp):
    e, A = entry(g, d, 3, _pa, _am)
    assert (e, A) == (phi, amp)


def test_extra_terms_leave_the_allowed_sector_alone():
    """Layer 1 and the selection rule are properties of the limit."""
    for a in (0, 1, 3):
        ex = [((2, 1, 0), a)] if a else []
        for g, d in [
            ((0, 1, 2), (0, 1, 2)),
            ((0, 0, 3), (0, 0, 3)),
            ((0, 1, 2), (1, 2, 0)),
            ((0, 0, 3), (1, 1, 1)),
        ]:
            got = entry(g, d, 3, _pa, _am, extra=ex)
            want = entry(g, d, 3, _pa, _am)
            assert got == want, (a, g, d)


def test_an_extra_term_opens_a_cheaper_route():
    """(2,1,0) is allowed with f = 0, so it undercuts the pure-Dwork routes,
    and the prefactor picks up |a|^2."""
    base = entry((1, 1, 1), (1, 1, 1), 3, _pa, _am)
    assert base == (Fraction(8, 3), 3)
    for a, amp in [(1, 1), (3, 9)]:
        e, A = entry((1, 1, 1), (1, 1, 1), 3, _pa, _am, extra=[((2, 1, 0), a)])
        assert e == Fraction(2)
        assert amp == A


def test_reduction_terminates_and_lands_in_the_basis():
    mons, co = dwork_pencil(3, [((2, 1, 0), 3)])
    R = reduce_section((1, 1, 1), mons, co, 3)
    assert all(min(t) == 0 for t in R)
    assert R[(2, 1, 0)] == {1: Fraction(3)}


def test_k6_non_allowed_section():
    """(2,2,2) reduces at cost 2 to allowed targets; dominant exponent is 4 and prefactor is 12."""
    e, A = entry((2, 2, 2), (2, 2, 2), 3, _pa, _am)
    assert e == Fraction(4)
    assert Fraction(12) == A


def test_complex_extra_term():
    """Complex coefficient a_m conjugates in the second argument."""
    a = 1 + 2j
    e, A = entry((1, 1, 1), (1, 1, 1), 3, _pa, _am, extra=[((2, 1, 0), a)])
    assert e == Fraction(2)
    assert A is not None
    assert abs(complex(A) - abs(a) ** 2) < 1e-12
