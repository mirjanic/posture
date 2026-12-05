"""Regression tests for posture.  Run with `python -m pytest tests/ -v`."""

from fractions import Fraction

import numpy as np

from posture.core.polytope import exact, volume_and_facets
from posture.reference import torus_floor_law
from posture.solver.laguerre import LaguerreProblem

# ---------------------------------------------------------------- polytope


def test_simplex_volumes():
    for d in (1, 2, 3, 4):
        A = np.vstack([np.eye(d), -np.ones((1, d))])
        b = np.concatenate([np.zeros(d), np.ones(1)])
        vol, _ = volume_and_facets(A, b, d)
        assert abs(vol - 1.0 / _fact(d)) < 1e-12


def _fact(d):
    out = 1
    for i in range(2, d + 1):
        out *= i
    return out


def test_simplex_volume_exact():
    """Exact rational volumes, and immunity to duplicated constraints."""
    for d in (1, 2, 3):
        A = exact(np.vstack([np.eye(d), -np.ones((1, d))]))
        b = exact(np.concatenate([np.zeros(d), np.ones(1)]))
        vol, _ = volume_and_facets(A, b, d)
        assert vol == Fraction(1, _fact(d))
        # duplicating every constraint must not change the volume
        A2 = np.vstack([A, A])
        b2 = np.concatenate([b, b])
        vol2, _ = volume_and_facets(A2, b2, d)
        assert vol2 == vol, f"dedupe failed in d={d}: {vol2} != {vol}"


def test_facet_measures_sum():
    """Divergence identity: d*vol = sum_j b_j W_j."""
    rng = np.random.default_rng(0)
    d = 3
    A = np.vstack([np.eye(d), -np.ones((1, d)), rng.normal(size=(4, d))])
    b = np.concatenate([np.zeros(d), np.ones(1), np.full(4, 2.0)])
    vol, W = volume_and_facets(A, b, d)
    assert abs(d * vol - float(b @ W)) < 1e-10


# ---------------------------------------------------------------- torus


def test_torus_reproduces_floor_law():
    for k in range(2, 13):
        P = LaguerreProblem(3, k).solve(tol=1e-12)
        for a, f in zip(P.sites, P.f, strict=True):
            assert abs(f - torus_floor_law(a, k)) < 1e-7, (k, a, f)


def test_torus_exact_certificate():
    """In d=1 the conditions are linear, so the solution is rational and the
    equal-volume deviation must be exactly zero."""
    for k in range(2, 9):
        P = LaguerreProblem(3, k).solve(tol=1e-13)
        D = 4 * k * k
        theta_q = [Fraction(round(x * D), D) for x in P.theta]
        dev, _vols, _target = P.certify(theta_q)
        assert dev == 0, f"k={k}: exact deviation {dev}"
        for i, _ky in enumerate(P.skel.keys):
            expect = torus_floor_law(P.sites[P.reps[i]], k)
            assert abs(float(theta_q[i]) - expect) < 1e-12


# ---------------------------------------------------------------- K3


def test_k3_k2_matches_algebraic_value():
    """The K3 k=2 top exponent is the algebraic number 2/3 - 2*sqrt(10)/15
    (minimal polynomial 15x^2 - 20x + 4), not a rational: in d = 2 the
    equal-volume conditions are quadratic."""
    P = LaguerreProblem(4, 2).solve(tol=1e-12)
    expected = 2 / 3 - 2 * np.sqrt(10) / 15  # 0.2450296453108828
    assert abs(P.table()[(2, 0, 0, 0)] - expected) < 1e-9


def test_k3_converges():
    P = LaguerreProblem(4, 8).solve(tol=1e-8)
    assert P.residual < 1e-6


# ---------------------------------------------------------------- backends


def test_backends_agree():
    """The general divergence recursion must reproduce the fast routines.

    (5, 3) has octahedral vertices at the solution: the recursion only solves
    it since flat polytopes get zero volume in floating point.
    """
    for n, k in ((3, 6), (4, 5), (5, 3)):
        fast = LaguerreProblem(n, k, backend="auto").solve(tol=1e-11)
        gen = LaguerreProblem(n, k, backend="general").solve(tol=1e-11)
        assert np.max(np.abs(fast.theta - gen.theta)) < 1e-6, (n, k)


def test_chi_scales_linearly():
    a = LaguerreProblem(3, 8, chi=1.0).solve(tol=1e-12)
    b = LaguerreProblem(3, 8, chi=2.0).solve(tol=1e-12)
    assert np.max(np.abs(2 * a.theta - b.theta)) < 1e-8


def test_total_volume():
    for n, k in ((3, 7), (4, 5), (5, 2)):
        P = LaguerreProblem(n, k).solve(tol=1e-9)
        _, _, _, v = P.evaluate(P.theta)
        assert abs(float(v @ P.counts) - P.skel.volB) < 1e-8, (n, k)
