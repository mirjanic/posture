"""The elimination backends: selection, golden values, and sage agreement."""

from fractions import Fraction

import pytest
import sympy as sp

from posture.exact import closed_form
from posture.exact.eliminate import SageBackend, SympyBackend, get_backend
from posture.solver.laguerre import LaguerreProblem

x = sp.Symbol("x")

#: golden exact values, as sympified strings (exact rational arithmetic)
GOLDEN_42 = sp.sympify("2/3 - 2*sqrt(10)/15")  # 0.2450296453108828
GOLDEN_43 = sp.sympify("sqrt(30)/15")  # 0.3651483716701107
GOLDEN_52 = sp.sympify("1/2 - 3**(2/3)/6")  # 0.1533193628246826


# ---------------------------------------------------------------------------
# helpers
# ---------------------------------------------------------------------------


def _system(n, k):
    """The verified exact system at (n, k), plus the numeric reference point."""
    out = closed_form.analyse(n, k, solve=False, verbose=False)
    assert out["checks"]["ok"]
    P = out["problem"]
    ref = [P.theta[r] for r in range(P.M) if r != out["gauge"]]
    return out, ref


def _values_by_key(out, sol):
    """{orbit key: exact value} from a backend solution, gauge included."""
    P, w, gauge = out["problem"], out["symbols"], out["gauge"]
    vals = {**sol["values"], w[gauge]: sp.Integer(0)}
    return {tuple(P.skel.keys[r]): vals[w[r]] for r in range(P.M)}


def _minpoly_by_key(out, sol, key):
    P, w = out["problem"], out["symbols"]
    r = list(map(tuple, P.skel.keys)).index(tuple(key))
    return sol["minpolys"][w[r]]


def _assert_minpoly(mp, expected: str):
    """mp (a Poly in its unknown) is the expected integer polynomial."""
    u = mp.gens[0]
    assert sp.expand(mp.as_expr().subs(u, x) - sp.sympify(expected)) == 0


@pytest.fixture(scope="module")
def system_42():
    return _system(4, 2)


@pytest.fixture(scope="module")
def system_52():
    return _system(5, 2)


# ---------------------------------------------------------------------------
# backend selection
# ---------------------------------------------------------------------------


def test_explicit_sympy_backend():
    assert isinstance(get_backend("sympy"), SympyBackend)


def test_auto_matches_sage_discovery():
    got = get_backend("auto")
    want = SageBackend if SageBackend.find() is not None else SympyBackend
    assert isinstance(got, want)


def test_auto_falls_back_to_sympy_without_sage(monkeypatch):
    monkeypatch.setattr(SageBackend, "find", staticmethod(lambda: None))
    assert isinstance(get_backend("auto"), SympyBackend)


def test_sage_requested_but_absent_is_a_clear_error(monkeypatch):
    monkeypatch.setattr(SageBackend, "find", staticmethod(lambda: None))
    with pytest.raises(RuntimeError, match="SageMath"):
        get_backend("sage")
    with pytest.raises(RuntimeError, match="SageMath"):
        SageBackend()


def test_sage_backend_with_a_bad_executable_fails_loudly():
    be = SageBackend(executable="/nonexistent/definitely-not-sage")
    w0 = sp.Symbol("w0", real=True)
    with pytest.raises(RuntimeError, match="could not be started"):
        be.solve([w0 - 1], [w0], [1.0])  # pyrefly: ignore[unsupported-operation]


def test_unknown_backend_name_rejected():
    with pytest.raises(ValueError, match="unknown elimination backend"):
        get_backend("magma")


def test_backend_instance_passthrough():
    be = SympyBackend()
    assert get_backend(be) is be


# ---------------------------------------------------------------------------
# golden values, sympy backend
# ---------------------------------------------------------------------------


def test_sympy_golden_n4_k2(system_42):
    """f(2,0,0,0) = 2/3 - 2 sqrt(10)/15, minimal polynomial 15 x^2 - 20 x + 4."""
    out, ref = system_42
    sol = closed_form.solve_system(out["eqs"], out["unknowns"], ref, backend="sympy")
    assert sol is not None
    vals = _values_by_key(out, sol)
    v = vals[(2, 0, 0, 0)]
    assert sp.simplify(v - GOLDEN_42) == 0
    assert abs(float(v) - 0.2450296453108828) < 1e-15
    assert vals[(1, 1, 0, 0)] == 0
    _assert_minpoly(_minpoly_by_key(out, sol, (2, 0, 0, 0)), "15*x**2 - 20*x + 4")


def test_sympy_golden_n4_k3():
    """f(2,1,0,0) = sqrt(30)/15, minimal polynomial 15 x^2 - 2."""
    out, ref = _system(4, 3)
    sol = closed_form.solve_system(out["eqs"], out["unknowns"], ref, backend="sympy")
    assert sol is not None
    vals = _values_by_key(out, sol)
    v = vals[(2, 1, 0, 0)]
    assert sp.simplify(v - GOLDEN_43) == 0
    assert abs(float(v) - 0.3651483716701107) < 1e-15
    _assert_minpoly(_minpoly_by_key(out, sol, (2, 1, 0, 0)), "15*x**2 - 2")


def test_sympy_golden_n5_k2(system_52):
    """f(2,0,0,0,0) = 1/2 - 3^(2/3)/6, minimal polynomial 12 x^3 - 18 x^2 + 9 x - 1."""
    out, ref = system_52
    sol = closed_form.solve_system(out["eqs"], out["unknowns"], ref, backend="sympy")
    assert sol is not None
    vals = _values_by_key(out, sol)
    v = vals[(2, 0, 0, 0, 0)]
    assert sp.simplify(v - GOLDEN_52) == 0
    assert abs(float(v) - 0.1533193628246826) < 1e-15
    _assert_minpoly(_minpoly_by_key(out, sol, (2, 0, 0, 0, 0)), "12*x**3 - 18*x**2 + 9*x - 1")


def test_torus_linear_path_k14_reproduces_the_floor_law():
    """d = 1 makes the system linear: exact rationals floor(m^2/4)/k, fast."""
    out, ref = _system(3, 14)
    sol = closed_form.solve_system(out["eqs"], out["unknowns"], ref, backend="sympy")
    assert sol is not None
    assert all(mp is None for mp in sol["minpolys"].values())
    vals = _values_by_key(out, sol)
    for key, v in vals.items():
        m = key[0] - key[1]
        f = Fraction(m * m // 4, 14)
        assert v == sp.Rational(f.numerator, f.denominator)


def test_unsolved_problem_is_rejected():
    w = list(sp.symbols("w0:2", real=True))
    with pytest.raises(RuntimeError, match="not solved"):
        closed_form.volume_polynomials(LaguerreProblem(3, 2), w)


# ---------------------------------------------------------------------------
# sage agreement (live here, skipped where no sage is installed)
# ---------------------------------------------------------------------------

needs_sage = pytest.mark.skipif(SageBackend.find() is None, reason="no SageMath executable found")


def _assert_same_solution(sol_sage, sol_sympy):
    assert sol_sage is not None
    assert sol_sympy is not None
    assert sol_sage["values"].keys() == sol_sympy["values"].keys()
    for u in sol_sympy["values"]:
        assert sp.simplify(sol_sage["values"][u] - sol_sympy["values"][u]) == 0
        mp_s, mp_y = sol_sage["minpolys"][u], sol_sympy["minpolys"][u]
        assert (mp_s is None) == (mp_y is None)
        if mp_y is not None:
            assert sp.expand(mp_s.as_expr() - mp_y.as_expr()) == 0


@needs_sage
def test_sage_agrees_with_sympy_n4_k2(system_42):
    out, ref = system_42
    sol_y = closed_form.solve_system(out["eqs"], out["unknowns"], ref, backend="sympy")
    sol_s = closed_form.solve_system(out["eqs"], out["unknowns"], ref, backend="sage")
    _assert_same_solution(sol_s, sol_y)


@needs_sage
def test_sage_agrees_with_sympy_n5_k2(system_52):
    out, ref = system_52
    sol_y = closed_form.solve_system(out["eqs"], out["unknowns"], ref, backend="sympy")
    sol_s = closed_form.solve_system(out["eqs"], out["unknowns"], ref, backend="sage")
    _assert_same_solution(sol_s, sol_y)


@needs_sage
def test_auto_backend_solves_n4_k2(system_42):
    out, ref = system_42
    sol = closed_form.solve_system(out["eqs"], out["unknowns"], ref, backend="auto")
    assert sol is not None
    vals = _values_by_key(out, sol)
    assert sp.simplify(vals[(2, 0, 0, 0)] - GOLDEN_42) == 0
