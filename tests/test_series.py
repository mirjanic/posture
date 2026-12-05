"""The exact series algorithm, against the Tate reference."""

from fractions import Fraction

import pytest

from posture.analysis.offdiagonal import torus_exponent


@pytest.mark.slow
def test_k3_is_exact_including_off_ray():
    """All 22 entries at k = 3, in exact arithmetic, no floating point."""
    from posture.exact.series import pseudo_entries

    E = pseudo_entries(3)
    assert E[((0, 0, 3), (0, 3, 0))][0] == Fraction(8, 3)  # off-ray
    assert E[((1, 1, 1), (1, 1, 1))][0] == Fraction(8, 3)  # forbidden diagonal
    for (a, b), (e, _) in E.items():
        lat = torus_exponent(3, a, b)
        if lat is not None:
            assert e == lat, (a, b, e, lat)


@pytest.mark.slow
def test_off_ray_entries_are_recovered_at_k4():
    """The nine off-ray entries at k = 4, which the lattice reports as zero."""
    from posture.exact.series import pseudo_entries

    E = pseudo_entries(4, W=4)
    off = [(ab, e) for ab, (e, _) in E.items() if torus_exponent(4, *ab) is None]
    assert len(off) == 9
    assert all(e == Fraction(9, 4) for _, e in off)
