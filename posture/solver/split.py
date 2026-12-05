"""The equal-volume problem split by the facet rule: one flat problem, on one facet.

WHY IT SPLITS.  For symmetric weights a site's cell meets only the facets F_i of B
with alpha_i = max alpha (Lemma `rearrange`), and a site whose maximum is attained
r times keeps 1/r of its volume on each of those facets, because its stabiliser
permutes them.  On the interior of F_0 only the sites

    D_0 = { alpha in A_k : alpha_0 = max alpha }

compete, so the equal-volume weights f solve, on the single facet F_0,

    vol( Lag_alpha cap F_0 ) = (n / N) / r(alpha),      alpha in D_0,

in the normalised lattice volume in which every facet has volume 1 (as in
`FlatSkeleton`).  The chart of F_0 is that of `FlatSkeleton` (vertex label
(1, ..., n-1)): the cost 2 alpha.y + f_alpha is affine in the chart coordinates
with covector P_alpha = chi (alpha_j - alpha_1)_{j >= 2}, so on F_0 the problem is
semi-discrete transport from Lebesgue measure on a simplex to the uniform lattice
of points P_alpha, with bilinear cost.  Every wall of A inside D_0 is invisible in
this chart; the facet's own boundary is a true boundary of the split problem.

WHAT IT COSTS.  The S_{n-1}-orbits of D_0 are in bijection with the S_n-orbits of
A_k (sort the coordinates), so the unknowns are exactly those of `LaguerreProblem`
-- one weight theta per S_n orbit, in the same order -- and the solutions agree.
But a cell is now computed on one chart instead of n, against |D_0| ~ N/n
competitors instead of N.  In d >= 2 the competitors are, moreover, read off the
regular triangulation of the lifted points (P_alpha, c_alpha + f_alpha), which
bounds every unrestricted power cell, so a cell costs O(degree) clipping
(`posture.core.cells.power_cells`; in d = 2 interior cells come off the
triangulation in one vectorised pass).  The equations are solved by
damped Newton ascent on the concave dual, Levenberg-Marquardt style, from a warm
start interpolated off a coarser level (`warm_start`); `solve_split` runs the
ladder.  At n = 4 this reaches k ~ 400 in minutes, where the global solver stops
near k = 80.
"""

from __future__ import annotations

import math

import numpy as np
import scipy.sparse as sp
import scipy.sparse.linalg as spla

from ..core.cells import laguerre_cell, power_cells
from ..core.monomials import allowed_sites, orbit_key
from ..core.skeleton import Chart

__all__ = ["SplitProblem", "solve_split"]


class SplitProblem:
    """The equal-volume problem on the facet F_0 = {y_0 = 0}, with sites D_0.

    Parameters
    ----------
    n, k : int
        Family and level, as for `LaguerreProblem`.
    chi : float
        Weight convention; chi = 2 reproduces the base paper's exponents.
    backend, facet_backend : str
        Passed to `posture.core.cells.laguerre_cell`.

    Attributes after `solve`
    ------------------------
    theta : (M,) weights by S_n orbit, min 0 -- identical to `LaguerreProblem.theta`.
    f : (N,) weights on every allowed site (orbit-expanded), aligned with `sites`.
    volumes : (M,) total cell volume of each orbit's representative, which is
        n / N at the solution (the split volume times the multiplicity r).
    residual : max relative deviation of the split volumes from their targets.
    """

    def __init__(
        self,
        n: int,
        k: int,
        chi: float = 2.0,
        backend: str = "auto",
        facet_backend: str = "numpy",
    ) -> None:
        self.n, self.k, self.chi, self.d = n, k, chi, n - 2
        self.backend, self.facet_backend = backend, facet_backend

        allsites = allowed_sites(n, k)
        self.N = len(allsites)
        self.keys = sorted({orbit_key(a) for a in allsites})
        kidx = {ky: j for j, ky in enumerate(self.keys)}
        self.M = len(self.keys)
        # the full site set, for tables (same layout as LaguerreProblem)
        self.sites = allsites
        self.grp = np.array([kidx[orbit_key(a)] for a in allsites])
        self.counts = np.bincount(self.grp, minlength=self.M).astype(float)

        # D_0 and its orbit structure
        d0 = allsites[allsites[:, 0] == allsites.max(axis=1)]
        self.d0_sites = d0
        self.d0_grp = np.array([kidx[orbit_key(a)] for a in d0])
        self.d0_counts = np.bincount(self.d0_grp, minlength=self.M).astype(float)
        first = np.full(self.M, -1)
        for i, g in enumerate(self.d0_grp):
            if first[g] < 0:
                first[g] = i
        if (first < 0).any():
            raise RuntimeError("an S_n orbit misses D_0")  # cannot happen
        self.reps = first
        self.r = (d0 == d0[:, :1]).sum(axis=1)
        self.target = (n / self.N) / self.r[self.reps]  # per orbit, split volume

        verts = tuple(range(1, n))
        c = chi * d0[:, verts[0]].astype(float)
        P = chi * (d0[:, list(verts[1:])].astype(float) - d0[:, [verts[0]]].astype(float))
        self.chart = Chart(
            P=P,
            c=c,
            simplex=np.vstack([np.zeros(self.d), np.eye(self.d)]),
            weight=float(math.factorial(self.d)),
            label=verts,
        )
        self.theta = np.zeros(self.M)

    # ------------------------------------------------------------------
    def evaluate(
        self, theta: np.ndarray, want_hess: bool = True
    ) -> tuple[float, np.ndarray, sp.csr_matrix | None, np.ndarray]:
        """Objective Psi, its gradient, Hessian and per-orbit split cell volumes.

        Same conventions as `LaguerreProblem.evaluate`, on the single facet F_0:
        Psi = sum_orbits |orbit cap D_0| (integral of the winning piece over the
        representative cell - target * theta).  For d >= 2 the representative
        cells come from `power_cells` (one regular triangulation per call; in
        d = 2 vectorised); in d = 1, or with backend="general", from
        `laguerre_cell` one at a time against all competitors.
        """
        f = theta[self.d0_grp]
        if self.d >= 2 and self.backend != "general":
            vol_r, int_r, W = power_cells(
                self.chart,
                f,
                sites=self.reps,
                want_hess=want_hess,
                facet_backend=self.facet_backend,
            )
        else:
            vol_r = np.zeros(self.M)
            int_r = np.zeros(self.M)
            rows: list[int] = []
            cols: list[int] = []
            data: list[float] = []
            for r, i in enumerate(self.reps):
                v, ig, hs = laguerre_cell(
                    self.chart,
                    f,
                    i,
                    want_hess,
                    backend=self.backend,
                    facet_backend=self.facet_backend,
                    fold_walls=False,
                )
                vol_r[r], int_r[r] = v, ig
                if want_hess and hs:
                    for j, w in hs.items():
                        rows.append(r)
                        cols.append(int(j))
                        data.append(w)
            W = sp.csr_matrix((data, (rows, cols)), shape=(self.M, len(f))) if want_hess else None
        psi = float(int_r @ self.d0_counts) - float((self.target * self.d0_counts) @ theta)
        grad = self.d0_counts * (vol_r - self.target)
        H = None
        if want_hess:
            # orbit-reduce: interface of rep r with site j counts toward orbit(j)
            assert W is not None
            nd = len(f)
            S = sp.csr_matrix((np.ones(nd), (np.arange(nd), self.d0_grp)), shape=(nd, self.M))
            H = (W @ S).tocsr() - sp.diags(np.asarray(W.sum(axis=1)).ravel())
            H = sp.diags(self.d0_counts) @ H
            H = (0.5 * (H + H.T)).tocsr()
        return psi, grad, H, vol_r

    # ------------------------------------------------------------------
    def solve(
        self,
        tol: float = 1e-11,
        maxit: int = 300,
        verbose: bool = False,
        theta0: np.ndarray | None = None,
    ) -> SplitProblem:
        """Damped Newton ascent on the concave dual (Levenberg-Marquardt).

        The step solves (-H + mu D) delta = grad on the complement of one anchored
        orbit, D = diag(-H); a step is accepted when Psi does not decrease, else mu
        grows tenfold.  mu is dropped to zero once every cell holds 90% of its
        target, where the pure Newton step converges quadratically.  Stops at
        relative residual `tol`, or when the residual has stalled below 1e-7
        (roundoff in the cell volumes).
        """
        th = np.zeros(self.M) if theta0 is None else np.asarray(theta0, float).copy()
        th -= th.min()
        keep = np.ones(self.M, bool)
        keep[int(np.argmax(self.d0_counts))] = False  # anchor a large orbit
        psi, g, H, v = self.evaluate(th)
        mu = 1e-3
        hist = [np.inf] * 3
        err = np.inf
        for it in range(maxit):
            err = float(np.max(np.abs(v - self.target) / self.target))
            if verbose:
                ratio = float(np.min(v / self.target))
                print(f"    it {it:3d}  rel.res={err:.3e}  min vol/target={ratio:.3f}")
            if err < tol or (it > 3 and err < 1e-7 and err > 0.5 * hist[-3]):
                break
            hist.append(err)
            assert H is not None
            L = (-H)[keep][:, keep].tocsc()
            # damping scale: the Hessian diagonal, floored at the conductance an
            # orbit has once its cells are of lattice size, counts * weight / (chi k);
            # far from the solution (empty cells) the step is then a scaled gradient
            floor = self.d0_counts[keep] * self.chart.weight / (self.chi * self.k)
            dg = np.maximum(L.diagonal(), floor)
            while True:
                A_ = L + mu * sp.diags(dg) if mu > 0 else L
                delta = np.zeros(self.M)
                delta[keep] = spla.spsolve(A_.tocsc(), g[keep])
                if not np.all(np.isfinite(delta)):
                    mu = max(10 * mu, 1e-6)
                    continue
                trial = th + delta
                trial -= trial.min()
                psi_t, g_t, H_t, v_t = self.evaluate(trial)
                if psi_t >= psi - 1e-14 * max(1.0, abs(psi)):
                    break
                mu = max(10 * mu, 1e-6)
                if mu > 1e12:
                    raise RuntimeError("SplitProblem.solve: damped Newton stalled")
            th, psi, g, H, v = trial, psi_t, g_t, H_t, v_t
            mu = 0.0 if float(np.min(v / self.target)) > 0.9 else mu / 3
        self.theta = th - th.min()
        self.f = self.theta[self.grp]
        self.residual = err
        self.volumes = v * self.r[self.reps]
        return self

    # ------------------------------------------------------------------
    def warm_start(self, prev: SplitProblem) -> np.ndarray:
        """Interpolate a solved coarser level onto this one.

        The smooth object in the chart is the bilinear-cost potential
        w = c + f as a function of the site point P / k: the PL term c absorbs
        every wall of A.  Interpolate w/k (Clough-Tocher in d = 2, linear
        otherwise, nearest at hull points lost to rounding) and subtract c.
        """
        from scipy.interpolate import (
            CloughTocher2DInterpolator,
            LinearNDInterpolator,
            NearestNDInterpolator,
        )

        xo = prev.chart.P / prev.k
        wo = (prev.chart.c + prev.theta[prev.d0_grp]) / prev.k
        xn = self.chart.P[self.reps] / self.k
        if self.d == 1:
            order = np.argsort(xo[:, 0])
            w = np.interp(xn[:, 0], xo[order, 0], wo[order])
        else:
            interp = CloughTocher2DInterpolator if self.d == 2 else LinearNDInterpolator
            w = interp(xo, wo)(xn)
            bad = np.isnan(w)
            if bad.any():
                w[bad] = NearestNDInterpolator(xo, wo)(xn[bad])
        th = self.k * w - self.chart.c[self.reps]
        return th - th.min()

    def table(self) -> dict[tuple[int, ...], float]:
        """f(alpha) keyed by S_n orbit (same as `LaguerreProblem.table`)."""
        return {ky: float(self.theta[i]) for i, ky in enumerate(self.keys)}


def solve_split(
    n: int,
    k: int,
    chi: float = 2.0,
    tol: float = 1e-11,
    kmin: int = 8,
    verbose: bool = False,
) -> SplitProblem:
    """Solve level k by a halving ladder k_j = ceil(k / 2^j) >= kmin, warm-started."""
    ladder = [k]
    while ladder[-1] // 2 >= kmin:
        ladder.append(-(-ladder[-1] // 2))
    prev = None
    for kk in reversed(ladder):
        P = SplitProblem(n, kk, chi=chi)
        P.solve(tol=tol, theta0=None if prev is None else P.warm_start(prev), verbose=verbose)
        if verbose:
            print(f"  n={n} k={kk}: orbits {P.M}, residual {P.residual:.1e}")
        prev = P
    assert prev is not None
    return prev
