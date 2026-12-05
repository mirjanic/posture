"""The rays are derived from the tropicalisation, not assumed."""

import pytest

from posture.analysis.pencils import dwork, rays, tropical_strata


@pytest.mark.parametrize("n", [3, 4])
def test_dwork_rays_are_recovered(n):
    mons, off = dwork(n)
    R = rays(mons, off, n, m=240 if n == 3 else 60)
    assert len(R) == n
    want = {tuple(n if j == i else 0 for j in range(n)) for i in range(n)}
    got = {tuple(x + 1 for x in r) for r in R.values()}  # r_j + 1 = n e_j
    assert got == want


@pytest.mark.parametrize(("n", "walls"), [(3, 3), (4, 10)])
def test_wall_strata_are_counted(n, walls):
    mons, off = dwork(n)
    S = tropical_strata(mons, off, n, m=240 if n == 3 else 60)
    assert sum(1 for k in S if len(k) > 2) == walls


def test_sign_of_the_offset_matters():
    """With +1 the distinguished monomial never attains the min, so the tie
    locus is between pairs of z_i^n and the rays come out wrong -- the stratum
    count is unchanged, which is what makes the error easy to miss."""
    mons, _ = dwork(3)
    good = set(rays(mons, [0, 0, 0, -1], 3, m=120).values())
    bad = set(rays(mons, [0, 0, 0, +1], 3, m=120).values())
    assert good == {(2, -1, -1), (-1, 2, -1), (-1, -1, 2)}
    assert bad == {(3, -3, 0), (3, 0, -3), (0, 3, -3)}
    assert len(good) == len(bad) == 3
