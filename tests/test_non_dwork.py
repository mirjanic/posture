"""Tests for non-Dwork lattice algorithms and Cefalù quartics."""

from fractions import Fraction

import pytest

from posture.analysis.offdiagonal import cefalu_exponent, non_dwork_exponent
from posture.analysis.reduction import cefalu_pencil
from posture.solver.laguerre import LaguerreProblem


@pytest.fixture(scope="module")
def P_k4():
    return LaguerreProblem(4, 4).solve(tol=1e-10)


def test_cefalu_pencil_structure():
    mons, coeffs = cefalu_pencil(Fraction(1, 2))
    assert len(mons) == 10
    assert coeffs[0] == Fraction(5, 6)
    assert coeffs[4] == Fraction(-1, 3)


def test_cefalu_allowed_entries_are_lambda_invariant(P_k4):
    """Allowed entries (min = 0) solve the Monge-Ampere problem on B and are invariant under lambda."""
    for lam in (0.0, 0.5, 1.0, 2.0):
        r_fermat = cefalu_exponent(P_k4, (4, 0, 0, 0), (4, 0, 0, 0), lam)
        r_cross = cefalu_exponent(P_k4, (2, 2, 0, 0), (2, 2, 0, 0), lam)
        assert abs(r_fermat["phi"] - 0.93476349) < 1e-6
        assert abs(r_cross["phi"] - 0.38840749) < 1e-6


def test_cefalu_forbidden_entry_exponent_jump_and_prefactor(P_k4):
    """(1,1,1,1) is forbidden. At lam=0 (pure Dwork) Phi = 2.934763, A = 4.
    At lam > 0, cross-term route opens, Phi jumps to 2.388407, A(lam) = (8/3) lam^2.
    """
    # lam = 0
    r0 = cefalu_exponent(P_k4, (1, 1, 1, 1), (1, 1, 1, 1), 0.0)
    assert abs(r0["phi"] - 2.93476349) < 1e-6
    assert abs(r0["prefactor"] - 4.0) < 1e-6

    # lam > 0
    for lam in (0.5, 1.0, 1.5, 3.0):
        r = cefalu_exponent(P_k4, (1, 1, 1, 1), (1, 1, 1, 1), lam)
        assert abs(r["phi"] - 2.38840749) < 1e-6
        expected_amp = (8.0 / 3.0) * (lam**2)
        assert abs(r["prefactor"] - expected_amp) < 1e-6


def test_non_dwork_complex_parameter(P_k4):
    """Complex parameters in deformation terms conjugate properly."""
    a_param = 1 + 2j
    mons = [(4, 0, 0, 0), (0, 4, 0, 0), (0, 0, 4, 0), (0, 0, 0, 4), (2, 2, 0, 0)]
    coeffs = [1.0, 1.0, 1.0, 1.0, a_param]
    r = non_dwork_exponent(P_k4, (1, 1, 1, 1), (1, 1, 1, 1), mons, coeffs)
    assert r["phi"] is not None
    assert abs(r["prefactor"] - abs(a_param) ** 2) < 1e-12
