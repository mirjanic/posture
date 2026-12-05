"""The pseudo-inverse baseline, against which the lattice is checked."""

from fractions import Fraction
from typing import cast

import pytest

from posture.analysis.offdiagonal import torus_exponent
from posture.exact.tate import entry_exponents


@pytest.mark.slow
def test_k3_matches_the_lattice_everywhere():
    """H = c G^+ reproduces every k = 3 entry, allowed and forbidden.

    These are also the measured balanced-metric exponents: 0, -2/3, -1, -5/3,
    -8/3 in the opposite sign convention.
    """
    ex = entry_exponents(3, t1=9, t2=13, dps=120)
    seen = 0
    for (a, b), v in ex.items():
        lat = torus_exponent(3, a, b)
        if lat is None:
            continue  # off-ray: nonzero here, annihilated by the rule
        seen += 1
        assert abs(float(lat) - v) < 2e-3, (a, b, lat, v)
    assert seen > 15


@pytest.mark.slow
def test_off_ray_entries_are_nonzero():
    """(0,0,3) vs (0,3,0) differs by r_2 - r_1: in the ray lattice, off every ray."""
    ex = entry_exponents(3, t1=9, t2=13, dps=120)
    assert torus_exponent(3, (0, 0, 3), (0, 3, 0)) is None
    assert abs(ex[((0, 0, 3), (0, 3, 0))] - 8 / 3) < 2e-3


@pytest.mark.parametrize(
    ("k", "gamma", "expected"),
    [
        (3, (1, 1, 1), 3),
        (4, (1, 1, 2), 2),
        (4, (2, 1, 1), 2),
        (4, (0, 2, 2), 1),
        (4, (2, 2, 0), 1),
        (3, (0, 1, 2), 1),
        (4, (0, 0, 4), 1),
    ],
)
def test_torus_prefactor_counts_routes(k, gamma, expected):
    """A is the number of distinct cheapest reductions; 1 when the route is unique."""
    from posture.analysis.offdiagonal import torus_prefactor

    assert torus_prefactor(k, gamma) == expected


@pytest.mark.slow
def test_torus_prefactor_matches_the_tate_curve():
    from posture.analysis.offdiagonal import torus_exponent, torus_prefactor
    from posture.exact.tate import prefactors

    for k in (3, 4):
        for (a, b), (_, A2, _) in prefactors(k, 10, 16, 170).items():
            if torus_exponent(k, a, b) is None:
                continue
            pre = float(cast("Fraction | float", torus_prefactor(k, a, b)))
            assert abs(pre - A2) < 5e-3, (k, a, b, A2)
