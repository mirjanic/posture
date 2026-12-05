"""Tests for subleading asymptotic series spectrum and multi-term finite-t evaluation."""

from fractions import Fraction
from typing import cast

from posture.analysis.offdiagonal import torus_exponent, torus_prefactor
from posture.analysis.reduction import asymptotic_spectrum, eval_asymptotic_series
from posture.exact.tate import _mp, all_monomials, balanced_matrix


def test_asymptotic_spectrum_structure():
    """Verify that asymptotic_spectrum returns ordered (exponent, prefactor) pairs."""
    spec = asymptotic_spectrum(
        (0, 1, 2),
        (0, 1, 2),
        3,
        lambda a, b: torus_exponent(3, a, b),
        lambda a, b: torus_prefactor(3, a, b),
        max_cost=3,
    )
    assert len(spec) >= 2
    # Check strict ordering of exponents
    for i in range(len(spec) - 1):
        assert spec[i][0] < spec[i + 1][0]
    # Leading term exponent is 0
    assert spec[0][0] == Fraction(0)
    assert spec[0][1] == Fraction(1)


def test_eval_asymptotic_series_improves_precision_at_finite_t():
    """Verify that adding subleading terms reduces finite-t metric error against Tate curve at t=10."""
    t_val = 10.0
    dps = 180
    mp = _mp(dps)
    S = all_monomials(3)
    _, H = balanced_matrix(3, t_val, dps)

    ref_idx = S.index((0, 0, 3))
    ref_v = abs(H[ref_idx, ref_idx])
    Phi_ref = float(cast(Fraction, torus_exponent(3, (0, 0, 3), (0, 0, 3))))
    c_flat = float(ref_v * mp.exp(mp.mpf(t_val) * Phi_ref))

    idx = S.index((0, 1, 2))
    tate_val = float(abs(H[idx, idx]) / c_flat)

    # 1-term leading
    term1 = eval_asymptotic_series(
        (0, 1, 2),
        (0, 1, 2),
        3,
        t_val,
        lambda a, b: torus_exponent(3, a, b),
        lambda a, b: torus_prefactor(3, a, b),
        max_terms=1,
        max_cost=3,
    )

    # Multi-term series (4 terms)
    term_multi = eval_asymptotic_series(
        (0, 1, 2),
        (0, 1, 2),
        3,
        t_val,
        lambda a, b: torus_exponent(3, a, b),
        lambda a, b: torus_prefactor(3, a, b),
        max_terms=4,
        max_cost=3,
    )

    err1 = abs(tate_val - term1)
    err_multi = abs(tate_val - term_multi)

    # Multi-term error must be substantially smaller than 1-term error
    assert err1 > 1e-9
    assert err_multi < 1e-12
    assert err_multi < err1 / 1000.0
