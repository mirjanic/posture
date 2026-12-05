"""The equal-volume problem on the Weyl chamber of one facet: one site per orbit.

WHY IT REDUCES FURTHER.  The facet-split problem (`posture.solver.split`) lives on the
facet F_0 = {y_0 = 0} with the sites D_0 = {alpha_0 = max alpha}, and its weights
are symmetric under the S_{n-1} permuting coordinates 1..n-1.  On the chamber

    C = { y in F_0 : y_1 >= y_2 >= ... >= y_{n-1} }

only *sorted* sites win: if alpha_i > alpha_{i+1}, the transposed site s_i alpha is
in D_0, has the same weight, and costs chi (alpha_{i+1} - alpha_i)(y_i - y_{i+1}) <= 0
less, so on C the diagram of D_0 is the diagram of the sorted sites alone.  Every
S_n orbit has exactly one sorted representative in D_0,

    alpha = (kappa_0, kappa_{n-1}, ..., kappa_1)     (kappa = the orbit key, so alpha_1 = 0),

and its cell on F_0 is the union of the |Stab(alpha)| images of its piece in C under
the stabiliser of (alpha_1, ..., alpha_{n-1}) in S_{n-1}.  The equal-volume weights
therefore solve the flat transport problem on C, one site per orbit:

    vol( Lag_alpha cap C ) = (n / N) / ( r(alpha) |Stab(alpha)| ),

r(alpha) the multiplicity of the largest coordinate, in the normalised measure in
which every facet has volume 1 (C then has 1/(n-1)!).  Same unknowns, same order
(`posture.core.monomials.orbit_keys`), same solution as `SplitProblem` and
`LaguerreProblem` -- pinned in tests/test_chamber.py -- with (n-1)! times fewer
sites than the split problem, and none of the bookkeeping of orbit counts.

COORDINATES.  C is the simplex with vertices v_m = (1, ..., 1, 0, ..., 0)/m (m ones),
m = 1..n-1.  In its barycentric coordinates z = (lambda_2, ..., lambda_{n-1}) the
cost of alpha is

    chi alpha.y = chi sum_{m >= 2} lambda_m A_m(alpha) / m,     A_m = alpha_1 + ... + alpha_m,

so the chart has covectors P_alpha = chi (A_m / m)_{m >= 2}, no constant term (all
sorted sites have alpha_1 = 0 and tie at v_1), the reference simplex, and weight
(n-2)!/(n-1)!.  The walls of C are true boundaries: the reflection walls
y_i = y_{i+1} because the problem is folded there, the last wall y_{n-1} = 0 because it
is the facet's own ridge (as in the split problem).  The cells, clipped to C, all
come from one regular triangulation (`posture.core.cells.clipped_cells`).

Because every site ties at v_1 when theta = 0, the chamber problem cannot be started
cold; `solve` starts it from the split solution at small k, and `warm_start`
interpolates solved lower levels -- typically k-1 and k-2, averaged.
"""

from __future__ import annotations

import logging
import math
from collections.abc import Callable, Sequence
from dataclasses import dataclass

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from ..core.cells import clipped_cells, power_cells
from ..core.monomials import orbit_keys
from ..core.skeleton import Chart

__all__ = ["ChamberProblem", "Level", "solve_chamber"]

logger = logging.getLogger(__name__)


@dataclass
class Level:
    """A solved level: the orbit keys (M, n), in solver order, and theta (M,), min 0."""

    n: int
    k: int
    kappa: np.ndarray
    theta: np.ndarray


class ChamberProblem:
    """The equal-volume problem on the chamber C of the facet F_0, one site per orbit.

    Parameters
    ----------
    n, k : int
        Family and level, as for `LaguerreProblem`.
    chi : float
        Weight convention; chi = 2 reproduces the base paper's exponents.

    Attributes after `solve`
    ------------------------
    theta : (M,) weights by S_n orbit, min 0 -- identical to `SplitProblem.theta`.
    volumes : (M,) total cell volume on B of each orbit's representative, n / N at
        the solution (the chamber volume times r |Stab|).
    residual : max relative deviation of the chamber volumes from their targets.
    """

    def __init__(self, n: int, k: int, chi: float = 2.0) -> None:
        if n < 4:
            raise ValueError("the chamber problem needs d = n - 2 >= 2 (use SplitProblem)")
        self.n, self.k, self.chi, self.d = n, k, chi, n - 2
        kappa = orbit_keys(n, k)
        self.kappa = kappa
        self.M = len(kappa)
        self.N = math.comb(k + n - 1, n - 1) - (math.comb(k - 1, n - 1) if k > n - 1 else 0)
        # sorted representative: alpha_0 = kappa_0, (alpha_1 .. alpha_{n-1}) ascending
        self.alpha = np.column_stack([kappa[:, 0], kappa[:, :0:-1]])
        self.r = (kappa == kappa[:, :1]).sum(axis=1)
        # |Stab| of (alpha_1..alpha_{n-1}) in S_{n-1}: product of multiplicity factorials
        tail = kappa[:, 1:]
        stab = np.ones(self.M, dtype=np.int64)
        run = np.ones(self.M, dtype=np.int64)
        for j in range(1, tail.shape[1]):
            run = np.where(tail[:, j] == tail[:, j - 1], run + 1, 1)
            stab *= run
        self.stab = stab
        self.target = (n / self.N) / (self.r * stab)
        A = np.cumsum(self.alpha[:, 1:], axis=1).astype(float)  # A_m, m = 1..n-1
        d = self.d
        self.chart = Chart(
            P=chi * (A / np.arange(1, n))[:, 1:],
            c=np.zeros(self.M),
            simplex=np.vstack([np.zeros(d), np.eye(d)]),
            weight=math.factorial(d) / math.factorial(n - 1),
            label=tuple(range(1, n)),
        )
        self.theta = np.zeros(self.M)
        self.residual = np.inf
        self.volumes = np.zeros(self.M)
        self.iterations = 0
        self.evaluations = 0

    # ------------------------------------------------------------------
    @property
    def keys(self) -> list[tuple[int, ...]]:
        """S_n orbit keys in the order of theta (as `SplitProblem.keys`)."""
        return [tuple(int(x) for x in row) for row in self.kappa]

    def level(self) -> Level:
        """The solution as a `Level` record, with a copy of theta."""
        return Level(self.n, self.k, self.kappa, self.theta.copy())

    # ------------------------------------------------------------------
    def cells(self, theta: np.ndarray, want_hess: bool = True):
        """(vol, integ, W) of every chamber cell; `power_cells` if a facet is degenerate."""
        try:
            return clipped_cells(self.chart, theta, want_hess)
        except RuntimeError:
            logger.warning("n=%d k=%d: degenerate lower facet, per-cell fallback", self.n, self.k)
            vol, integ, W = power_cells(self.chart, theta, want_hess=want_hess)
            return vol, integ, (None if W is None else 0.5 * (W + W.T).tocsr())

    def evaluate(
        self, theta: np.ndarray, want_hess: bool = True
    ) -> tuple[float, np.ndarray, sp.csr_matrix | sp.csr_array | None, np.ndarray]:
        """Objective Psi, its gradient, Hessian and the chamber cell volumes.

        Psi(theta) = int_C min_alpha (P_alpha.z + theta_alpha) - sum target.theta is
        concave; its gradient is vol - target and its Hessian W - diag(W 1), W the
        interface measures.
        """
        vol, integ, W = self.cells(theta, want_hess)
        psi = float(integ.sum()) - float(self.target @ theta)
        H = None
        if want_hess:
            assert W is not None
            H = (W - sp.diags(np.asarray(W.sum(axis=1)).ravel())).tocsr()
        self.evaluations += 1
        return psi, vol - self.target, H, vol

    # ------------------------------------------------------------------
    def solve(
        self,
        tol: float = 1e-11,
        maxit: int = 200,
        verbose: bool = False,
        theta0: np.ndarray | None = None,
        callback: Callable[[int, np.ndarray, float], None] | None = None,
    ) -> ChamberProblem:
        """Damped Newton ascent on the concave dual (Levenberg-Marquardt).

        As `SplitProblem.solve`: the step solves (-H + mu D) delta = grad on the
        complement of one anchored site, D = diag(-H) floored at the conductance of a
        lattice-sized cell, target k / chi; a step is accepted when Psi does not
        decrease, else mu grows tenfold; mu is zero whenever every cell holds 90% of
        its target, where the Newton step converges quadratically.

        The linear systems are solved inexactly, to relative accuracy O(err), which
        keeps the convergence quadratic (`_solve_spd`: LU, then CG preconditioned
        with the stale factorisation, in d = 2; Jacobi-preconditioned CG in d = 3).
        Stops at relative residual max(tol, 2e-16 k^2) -- the weights are of
        size k, so the cell vertices, and with them the volumes, carry an absolute
        roundoff of order k eps on cells of size 1/k -- or when below 1e-8 a step
        has gained less than a factor ten (the roundoff floor), keeping the best
        iterate.  Without `theta0` the level is solved from scratch
        (`solve_chamber`).  `callback(it, theta, err)` runs after every accepted
        step -- a checkpoint hook.
        """
        if theta0 is None:
            theta0 = solve_chamber(self.n, self.k, chi=self.chi, tol=1e-6).theta
        tol = max(tol, 2e-16 * self.k**2)
        th = np.asarray(theta0, float) - float(np.min(theta0))
        keep = np.ones(self.M, bool)
        keep[int(np.argmax(self.target))] = False  # gauge: anchor a large cell
        floor = self.target[keep] * self.k / self.chi
        psi, g, H, v = self.evaluate(th)
        mu = 0.0 if float(np.min(v / self.target)) > 0.9 else 1e-3
        lu = None
        prev = np.inf
        best = (np.inf, th, v)
        it = 0
        for it in range(maxit):
            err = float(np.max(np.abs(v - self.target) / self.target))
            if err < best[0]:
                best = (err, th, v)
            if verbose:
                ratio = float(np.min(v / self.target))
                print(f"    it {it:3d}  rel.res={err:.3e}  min vol/target={ratio:.3f}", flush=True)
            if err < tol or (err < 1e-8 and err > 0.1 * prev):
                break
            prev = err
            assert H is not None
            L = (-H)[keep][:, keep].tocsc()
            dg = np.maximum(L.diagonal(), floor)
            while True:
                A_ = (L + mu * sp.diags(dg)).tocsc() if mu > 0 else L
                delta = np.zeros(self.M)
                # inexact Newton: forcing term O(err) keeps the convergence quadratic
                rtol = max(1e-12, min(1e-2, 0.1 * err))
                delta[keep], lu = _solve_spd(A_, g[keep], lu, self.d, rtol)
                if not np.all(np.isfinite(delta)):
                    mu, lu = max(10 * mu, 1e-6), None
                    continue
                trial = th + delta
                trial -= trial.min()
                psi_t, g_t, H_t, v_t = self.evaluate(trial)
                if psi_t >= psi - 1e-14 * max(1.0, abs(psi)):
                    break
                mu = max(10 * mu, 1e-6)
                if mu > 1e12:
                    raise RuntimeError("ChamberProblem.solve: damped Newton stalled")
            th, psi, g, H, v = trial, psi_t, g_t, H_t, v_t
            mu = 0.0 if float(np.min(v / self.target)) > 0.9 else mu / 3
            if callback is not None:
                callback(it, th, float(np.max(np.abs(v - self.target) / self.target)))
        err, th, v = best
        self.theta = th - th.min()
        self.residual = err
        self.iterations = it
        self.volumes = v * self.r * self.stab
        return self

    # ------------------------------------------------------------------
    def warm_start(self, prev: Sequence[Level | ChamberProblem]) -> np.ndarray:
        """Interpolate solved lower levels (normally k-1 and k-2) onto this one.

        The smooth object is u = theta / k' as a function of the site point
        x = (alpha_2, ..., alpha_{n-1}) / k' -- the chamber's continuum coordinate --
        made gauge-free by subtracting its value at the vertex site (k', 0, ..., 0).
        Each of the (at most two) nearest levels is interpolated onto this level's
        points by moving least squares (`_mls`), and the two interpolants are
        averaged.  Averaging beats extrapolating in k: between neighbouring levels
        u moves by O(k^-3), far less than the interpolation error, and lattices of
        coprime spacings 1/(k-1), 1/(k-2) interleave differently with 1/k, so their
        errors partly cancel (n = 4, k = 160: initial residual 0.11 averaged, 0.15
        from k-1 alone, 0.23 extrapolated in 1/k^2).

        Almost all of the error sits within a few lattice steps of the boundary of
        the site simplex, where the fit is one-sided (n = 4, k = 160: 4e-4 there,
        1e-5 inside, against a cell scale chi/k = 1e-2), so sites with a gap
        (alpha_2, alpha_{i+1} - alpha_i, alpha_0 - alpha_{n-1}) below 6 get a fit of
        degree 5 in d = 2 or 4 in d = 3, the rest degree 2; the initial residual
        then drops to 0.03 (n = 4, k = 160) and 0.1 (n = 5, k = 60).  Returns theta0
        (min 0).
        """
        levels = sorted(prev, key=lambda L: -L.k)[:2]
        a = self.alpha
        xt = a[:, 2:].astype(float) / self.k
        gaps = np.diff(np.column_stack([a[:, 1:], a[:, 0]]), axis=1)
        edge = gaps.min(axis=1) < 6
        deg_edge = 5 if self.d == 2 else 4
        u = np.zeros(self.M)
        for L in levels:
            xs, us = _coords(L), _gauge_free(L)
            if (~edge).any():
                u[~edge] += _mls(xs, us, xt[~edge], 2)
            if edge.any():
                u[edge] += _mls(xs, us, xt[edge], deg_edge)
        th = self.k * u / len(levels)
        return th - th.min()

    def table(self) -> dict[tuple[int, ...], float]:
        """f(alpha) keyed by S_n orbit (same as `LaguerreProblem.table`)."""
        return {ky: float(self.theta[i]) for i, ky in enumerate(self.keys)}


def _coords(L: Level | ChamberProblem) -> np.ndarray:
    """Continuum site coordinates (alpha_2, ..., alpha_{n-1}) / k of a level."""
    alpha_tail = L.kappa[:, -2:0:-1]  # kappa_{n-2} .. kappa_1 = alpha_2 .. alpha_{n-1}
    return alpha_tail.astype(float) / L.k


def _gauge_free(L: Level | ChamberProblem) -> np.ndarray:
    """theta / k minus its value at the vertex site (k, 0, ..., 0)."""
    vtx = int(np.argmax(L.kappa[:, 0]))
    return (L.theta - L.theta[vtx]) / L.k


def _solve_spd(A: sp.csc_matrix, rhs: np.ndarray, lu, d: int, rtol: float):
    """Solve A x = rhs, A symmetric positive definite (a weighted mesh Laplacian).

    In d = 2 sparse LU has modest fill, and after the first Newton step the stale
    factorisation `lu` preconditions conjugate gradients to convergence in a few
    iterations; it is refactorised only if CG fails.  In d = 3 the fill of LU grows
    like M^(4/3) (n = 5, k = 160: 34 million entries, 10 s), while Jacobi-
    preconditioned CG converges in some hundreds of matrix products (there: 391,
    1.4 s), so it is used whenever the system is not small.  Returns (x, lu).
    """
    if d >= 3 and A.shape[0] > 8000:
        dinv = 1.0 / A.diagonal()
        x, info = spla.cg(
            A, rhs, M=spla.LinearOperator(A.shape, lambda r: dinv * r), rtol=rtol, maxiter=20000
        )
        if info == 0:
            return x, None
    elif lu is not None:
        x, info = spla.cg(A, rhs, M=spla.LinearOperator(A.shape, lu.solve), rtol=rtol, maxiter=50)
        if info == 0:
            return x, lu
    lu = spla.splu(A)
    return lu.solve(rhs), lu


def _mls(xs: np.ndarray, us: np.ndarray, xt: np.ndarray, degree: int) -> np.ndarray:
    """Moving least squares: at each target, the value of the local polynomial fit.

    The polynomial of the given degree is fitted, with weights 1 / (1 + (r/h)^2), to
    the 2 m + 4 nearest data points (m its number of coefficients), in offsets
    scaled by the distance h of the farthest of them.
    """
    from scipy.spatial import KDTree

    d = xs.shape[1]
    expo = np.array([e for e in np.ndindex(*(degree + 1,) * d) if sum(e) <= degree])
    nc = len(expo)
    K = min(len(xs), 2 * nc + 4)
    tree = KDTree(xs)
    out = np.empty(len(xt))
    chunk = max(500, 2_000_000 // (K * nc))  # bounds the (chunk, K, nc) design arrays
    for lo in range(0, len(xt), chunk):
        x = xt[lo : lo + chunk]
        dist, nb = tree.query(x, k=K)
        h = np.maximum(dist[:, -1:], 1e-300)
        z = (xs[nb] - x[:, None, :]) / h[:, :, None]  # (m, K, d)
        pw = [[np.ones(z.shape[:2])] for _ in range(d)]
        for c in range(d):
            for _ in range(degree):
                pw[c].append(pw[c][-1] * z[:, :, c])
        V = np.empty((len(x), K, nc))
        for i, e in enumerate(expo):
            col = pw[0][e[0]]
            for c in range(1, d):
                col = col * pw[c][e[c]]
            V[:, :, i] = col
        w = 1.0 / (1.0 + (dist / h) ** 2)
        Vw = V * w[:, :, None]
        G = np.matmul(Vw.transpose(0, 2, 1), V)
        G += 1e-12 * np.eye(nc)
        rhs = np.matmul(Vw.transpose(0, 2, 1), us[nb][:, :, None])
        out[lo : lo + chunk] = np.linalg.solve(G, rhs)[:, 0, 0]  # expo[0] = constant
    return out


def solve_chamber(
    n: int,
    k: int,
    chi: float = 2.0,
    tol: float = 1e-11,
    kmin: int = 12,
    verbose: bool = False,
) -> ChamberProblem:
    """Solve level k by a halving ladder k_j = ceil(k / 2^j) >= kmin, warm-started.

    The bottom level is solved by the facet-split problem (which starts cold), each
    rung after it by the chamber problem warm-started from the rungs below.
    """
    from .split import SplitProblem

    ladder = [k]
    while ladder[-1] // 2 >= kmin:
        ladder.append(-(-ladder[-1] // 2))
    done: list[Level] = []
    P = None
    for kk in reversed(ladder):
        P = ChamberProblem(n, kk, chi=chi)
        if not done:
            # the split solution, polished (and checked) on the chamber
            P.solve(tol=tol, theta0=SplitProblem(n, kk, chi=chi).solve(tol=tol).theta)
        else:
            P.solve(tol=tol, theta0=P.warm_start(done[-1:]), verbose=verbose)
        if verbose:
            print(f"  n={n} k={kk}: orbits {P.M}, residual {P.residual:.1e}", flush=True)
        done.append(P.level())
    assert P is not None
    return P
