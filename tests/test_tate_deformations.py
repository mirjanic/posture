"""Tests validating torus deformations against Tate curve integrations."""

from fractions import Fraction
from typing import cast

import pytest

from posture.analysis.offdiagonal import torus_exponent, torus_prefactor
from posture.exact.tate import _mp, deformed_balanced_matrix


@pytest.mark.slow
def test_torus_deformation_matches_tate_curve():
    """Verify that torus deformation extra terms match Tate curve integrations."""
    k = 3
    extra = [((2, 1, 0), 0.5)]
    dps = 160
    mp = _mp(dps)
    t1, t2 = 10.0, 16.0
    dt = mp.mpf(t2) - mp.mpf(t1)

    S, H1 = deformed_balanced_matrix(k, t1, extra=extra, dps=dps)
    _, H2 = deformed_balanced_matrix(k, t2, extra=extra, dps=dps)

    ref_diag = -(mp.log(abs(H2[S.index((0, 0, k)), S.index((0, 0, k))]))) + mp.log(
        abs(H1[S.index((0, 0, k)), S.index((0, 0, k))])
    )
    ref_diag_ex = float(ref_diag / dt)
    lat_ref = float(cast(Fraction, torus_exponent(k, (0, 0, k), (0, 0, k))))
    c0 = ref_diag_ex - lat_ref

    refA = max(abs(H2[S.index(a), S.index(a)]) for a in S if min(a) == 0)

    for i, a in enumerate(S):
        for j, b in enumerate(S):
            if i > j:
                continue
            v1, v2 = abs(H1[i, j]), abs(H2[i, j])
            if v1 == 0 or v2 == 0:
                continue
            tate_ex = float(-(mp.log(v2) - mp.log(v1)) / dt - c0)
            lat_ex = torus_exponent(k, a, b, extra=extra)

            if tate_ex > t2 / 4.0:
                continue

            if lat_ex is not None:
                assert abs(tate_ex - float(lat_ex)) < 0.01, (a, b, tate_ex, float(lat_ex))
                lat_pre = float(cast("Fraction | float", torus_prefactor(k, a, b, extra=extra)))
                tate_amp = float(abs(H2[i, j]) / refA * mp.exp(mp.mpf(t2) * mp.mpf(tate_ex)))
                assert abs(tate_amp - lat_pre) < 0.2, (a, b, tate_amp, lat_pre)
