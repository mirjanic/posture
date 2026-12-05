"""Edge-model fits F = c0 + c1 r^2 + c2 r^2 log r on solved levels (posture.analysis.asymptotics)."""

import numpy as np

from posture.analysis.asymptotics import fit_edge, stratum_data
from posture.solver.laguerre import LaguerreProblem


def test_torus_edge_coefficients():
    """F = (t-1/2)^2 exactly: c1 = 1, c2 = 0, and c0 = -1/(4k^2) for odd k."""
    for k in (10, 11, 12):
        P = LaguerreProblem(3, k).solve(tol=1e-12)
        xi, F = stratum_data(P, (0, 1))
        fit = fit_edge(xi[:, 0], F)
        assert abs(fit["c1"] - 1.0) < 1e-6
        assert abs(fit["c2"]) < 1e-6
        expect_c0 = 0.0 if k % 2 == 0 else -1.0 / (4 * k * k)
        assert abs(fit["c0"] - expect_c0) < 1e-6


def test_k3_converges_and_matches_paper_baseline():
    P = LaguerreProblem(4, 8).solve(tol=1e-8)
    assert P.residual < 1e-6
    xi, F = stratum_data(P, (0, 1))
    fit = fit_edge(xi[:, 0], F)
    assert abs(fit["c0"] - 0.125) < 0.02, fit["c0"]  # paper 1/8
    assert abs(fit["c1"] - 2 / 3) < 0.03, fit["c1"]  # paper 2/3
    assert fit["c2"] > 0.05  # a log term is present


def test_k3_log_term_is_needed():
    """A pure quadratic fits the edge markedly worse than one with r^2 log r."""
    P = LaguerreProblem(4, 10).solve(tol=1e-8)
    xi, F = stratum_data(P, (0, 1))
    t = xi[:, 0]
    m = np.abs(t - 0.5) > 1e-12
    r = (t - 0.5)[m]
    with_log = fit_edge(t, F)["rms"]
    X = np.column_stack([np.ones(m.sum()), r**2])
    c, *_ = np.linalg.lstsq(X, F[m], rcond=None)
    no_log = float(np.sqrt(((F[m] - X @ c) ** 2).mean()))
    assert no_log > 4 * with_log, (no_log, with_log)
