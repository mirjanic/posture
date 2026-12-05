"""The equal-volume Laguerre problem: exponents f(alpha) with no Donaldson iteration.

Solve, over weights f on the allowed monomials,

    vol( Lag_alpha(f) ) = Vol(B) / N     for every alpha,
    Lag_alpha = { y in B : chi alpha.y + f_alpha <= chi beta.y + f_beta  all beta }.

WHERE THIS COMES FROM.  Put u_i = log|z_i|, G^+_{gg} = e^{nu_g}.  The diagonal
ambient Donaldson map is a Laplace integral over the amoeba spine,

    T^+_X(G)_aa  ~  int_B exp( chi alpha.u - g(u) ) dmu,   g(u) = max_g (chi g.u + nu_g),

whose exponent equals -nu_alpha identically on Lag_alpha and is strictly
smaller off it.  Hence T^+_X(G)_aa ~ (N/Vol) e^{-nu_a} vol(Lag_a) and the fixed
point condition G_aa = T^+_X(G)_aa cancels the exponential, leaving equal cell
volumes.  Then lambda_alpha = -t f_alpha = nu_alpha.

Note the exponents are fractional (denominator k), so the fixed point is not
analytic in 1/psi: a Taylor expansion cannot see them, and the Newton-polygon
balancing that can is precisely the statement above.

CONVENTION chi.  chi = 2 pairs weights against |z^alpha|^2, matching
K = (1/k pi) log s^dag H s; chi = 1 pairs against |z^alpha|, the
non-archimedean norm ||sum c_a z^a|| = max|c_a| e^{lam_a/2}.  f scales
linearly, f(chi) = chi f(1); chi = 2 reproduces the base paper's exponents.

METHOD.  The dual

    Psi(f) = int_B min_alpha (chi alpha.y + f_alpha) dy - (Vol/N) sum_alpha f_alpha

is concave with grad Psi = vol(Lag) - Vol/N and Hessian the interface-length
graph Laplacian.  The solver maximises Psi with scipy's L-BFGS-B (options
`method='trust-exact'` / `'trust-ncg'` use the exact Hessian instead), then
polishes with a few hand-rolled damped Newton steps: the exact Hessian is
regularised along its single gauge null direction (theta -> theta + c) and
each step is accepted only if Psi increases (backtracking line search).  The
S_n symmetry reduces the unknowns to orbits and means only one representative
site per orbit needs its cell computed.

Cell geometry lives in `posture.core.cells`; exact Fraction certification lives
in `posture.solver.certify`.  The Qhull facet aggregation runs on numpy by
default; `facet_backend='jax'` opts into the jitted JAX aggregator (which sets
XLA_PYTHON_CLIENT_PREALLOCATE=false and pins JAX to the CPU, lazily, at first
use -- importing this module has no JAX side effects).
"""

from __future__ import annotations

import numpy as np
import scipy.sparse as sp
from beartype import beartype
from jaxtyping import jaxtyped

from ..core.cells import RankCache, laguerre_cell
from ..core.skeleton import Chart, FlatSkeleton
from ..types import ThetaF, WeightsF
from .certify import certify as _certify_exact
from .certify import rationalise as _rationalise

__all__ = ["LaguerreProblem"]


class _ExactHessian:
    """Caching exact-Hessian callable for scipy's trust-region methods.

    scipy invokes the Hessian several times at the same iterate and
    `evaluate(want_hess=True)` is expensive, so the latest (theta, H) pair is
    cached.  Returns the Hessian of the *objective* -Psi (i.e. minus the
    interface graph Laplacian).
    """

    def __init__(self, problem: LaguerreProblem, dense: bool) -> None:
        self._problem = problem
        self._dense = dense
        self._theta: np.ndarray | None = None
        self._H = None

    def __call__(self, theta: np.ndarray):
        if self._theta is None or not np.array_equal(theta, self._theta):
            th = theta - theta.min()
            _, _, H_new, _ = self._problem.evaluate(th, want_hess=True)
            assert H_new is not None  # guaranteed by want_hess=True
            self._theta = theta.copy()
            self._H = -H_new
        H = self._H
        assert H is not None  # always populated by the branch above on first call
        return H.toarray() if self._dense else H

    def dot(self, theta: np.ndarray, p: np.ndarray) -> np.ndarray:
        """Hessian-vector product at `theta` (scipy's hessp protocol)."""
        return self(theta).dot(p)


class LaguerreProblem:
    """The equal-volume Laguerre problem at level k on B = dSigma_{n-1}.

    Parameters
    ----------
    n, k : int
        Family (n = 3 torus, 4 quartic K3, 5 quintic) and level.
    chi : float
        Weight convention; chi = 2 reproduces the base paper's exponents.
    skeleton : FlatSkeleton, optional
        Custom affine structure (defaults to `FlatSkeleton(n, k, chi)`).
    backend : {"auto", "general"}
        Cell geometry backend; "general" forces the divergence recursion.
    facet_backend : {"numpy", "jax"}
        Facet aggregation backend for the Qhull cell routine (d >= 3).  "jax"
        is an explicit opt-in and imports JAX lazily on first use.
    """

    def __init__(
        self,
        n: int,
        k: int,
        chi: float = 2.0,
        skeleton: FlatSkeleton | None = None,
        backend: str = "auto",
        facet_backend: str = "numpy",
    ) -> None:
        if facet_backend not in ("numpy", "jax"):
            raise ValueError(f"unknown facet backend {facet_backend!r}")
        self.backend = backend
        self.facet_backend = facet_backend
        self.skel = skeleton if skeleton is not None else FlatSkeleton(n, k, chi)
        s = self.skel
        self.n, self.k, self.chi = s.n, s.k, s.chi
        self.d, self.N, self.M = s.d, s.N, s.M
        self.sites, self.grp, self.counts, self.reps = s.sites, s.grp, s.counts, s.reps
        self.target = s.target
        self.theta = np.zeros(self.M)

        self.rank_cache = RankCache()
        self.ensure_ranks(self.reps)

    def ensure_ranks(self, indices) -> None:
        """Cache the by-distance site ordering seen from each site in `indices`.

        Solving only ever needs the orbit representatives, so that is all the
        constructor builds.  Evaluating a cell at an arbitrary site -- which
        the transport diagnostics do -- needs its row too.
        """
        self.rank_cache.ensure(self.skel.charts, indices)

    # ------------------------------------------------------------------
    # one cell, numeric
    # ------------------------------------------------------------------
    def _cell(self, chart: Chart, f: WeightsF, i: int, want_hess: bool):
        """Cell of site i on `chart`: (volume, integral of the envelope, W by site).

        Thin wrapper over `posture.core.cells.laguerre_cell` with this problem's
        backends and rank cache.
        """
        return laguerre_cell(
            chart,
            f,
            i,
            want_hess,
            backend=self.backend,
            ranks=self.rank_cache,
            facet_backend=self.facet_backend,
        )

    # ------------------------------------------------------------------
    @jaxtyped(typechecker=beartype)
    def evaluate(
        self, theta: ThetaF, want_hess: bool = True
    ) -> tuple[float, np.ndarray, sp.csr_matrix | None, np.ndarray]:
        """Objective Psi, its gradient, Hessian and per-orbit cell volumes.

        Returns (psi, grad, H, vol_r) with H a sparse csr matrix (None when
        want_hess=False) and vol_r the volume of the representative cell of
        each orbit.
        """
        s = self.skel
        f = theta[self.grp]
        vol_r = np.zeros(self.M)
        int_r = np.zeros(self.M)

        H_rows: list[int] = []
        H_cols: list[int] = []
        H_data: list[float] = []
        Hr = None

        # No threading: Qhull is NOT thread-safe!
        for chart in s.charts:
            for r, i in enumerate(self.reps):
                v, ig, hs = self._cell(chart, f, i, want_hess)
                vol_r[r] += v
                int_r[r] += ig

                if want_hess and hs is not None:
                    for j, val in hs.items():
                        c_j = self.grp[j]
                        H_rows.append(r)
                        H_cols.append(c_j)
                        H_data.append(val)

                        H_rows.append(r)
                        H_cols.append(r)
                        H_data.append(-val)

        vol_tot = vol_r * self.counts
        psi = float(int_r @ self.counts) - self.target * float(self.counts @ theta)
        grad = vol_tot - self.target * self.counts

        if want_hess:
            Hr = sp.coo_matrix((H_data, (H_rows, H_cols)), shape=(self.M, self.M)).tocsr()
            # Scale by counts and symmetrize
            counts_diag = sp.diags(self.counts)
            Hr = counts_diag @ Hr
            Hr = 0.5 * (Hr + Hr.T)

        return psi, grad, Hr, vol_r

    # ------------------------------------------------------------------
    def _rel_residual(self, theta: ThetaF) -> float:
        """max |vol_r - target| / target at `theta` (already gauge-fixed)."""
        _, _, _, v = self.evaluate(theta, want_hess=False)
        return float(np.max(np.abs(v - self.target))) / self.target

    @jaxtyped(typechecker=beartype)
    def solve(
        self,
        tol: float = 1e-6,
        maxit: int = 500,
        verbose: bool = False,
        theta0: np.ndarray | None = None,
        method: str = "L-BFGS-B",
    ) -> LaguerreProblem:
        """Maximise Psi by `method`, then polish with damped Newton steps.

        scipy's minimiser (L-BFGS-B by default; 'trust-exact' and 'trust-ncg'
        use the exact Hessian) runs in a single call with iteration budget
        `maxit` -- restarting L-BFGS-B would discard its limited-memory
        curvature model and grind to a halt.  L-BFGS-B alone stalls at ~1e-9
        because that curvature model cannot navigate the flat basin near the
        optimum, so a few direct Newton steps with the exact Hessian then push
        the residual below `tol` (machine precision for small k); the polish
        loop carries the convergence check.  Sets theta, f, residual and
        volumes; returns self.
        """
        from scipy.optimize import minimize as _minimize

        th = np.zeros(self.M) if theta0 is None else np.asarray(theta0, float).copy()
        th -= th.min()

        def obj_and_grad(theta):
            t = theta - theta.min()
            psi, g, _, _ = self.evaluate(t, want_hess=False)
            return -psi, -g

        nit = 0

        def callback(xk):
            nonlocal nit
            nit += 1
            if verbose and nit % 10 == 0:
                print(f"    it {nit:3d}  rel.res={self._rel_residual(xk - xk.min()):.3e}")

        hess = _ExactHessian(self, dense=(method == "trust-exact"))
        extra: dict = {}
        if method == "trust-exact":
            extra = {"hess": hess, "options": {"maxiter": maxit, "gtol": 1e-12}}
        elif method == "trust-ncg":
            extra = {"hessp": hess.dot, "options": {"maxiter": maxit, "gtol": 1e-12}}
        else:
            extra = {"options": {"maxiter": maxit, "gtol": 1e-15, "ftol": 1e-30}}

        result = _minimize(obj_and_grad, th, method=method, jac=True, callback=callback, **extra)
        result.x -= result.x.min()
        th = result.x

        # ----- Newton polishing ------------------------------------------
        # A few direct Newton steps using the exact Hessian (already computed
        # by evaluate) push the residual to machine precision.  The Hessian is
        # negative semidefinite with a single null eigenvalue (the gauge shift
        # theta -> theta + c); we regularise minimally and project the step
        # onto the zero-mean subspace.
        for _newton in range(20):
            th = th - th.min()
            psi, g, H, v = self.evaluate(th, want_hess=True)
            res = float(np.max(np.abs(v - self.target))) / self.target
            if res < tol:
                break
            Hd = H.toarray() if hasattr(H, "toarray") else np.asarray(H)
            # Project out the gauge null (constant shift) explicitly:
            # P = I - (1/M) 11^T projects onto the zero-mean subspace.
            ones = np.ones(self.M) / self.M
            Hp = Hd - Hd @ np.outer(ones, ones) * self.M
            Hp = Hp - np.outer(ones, ones) @ Hp * self.M
            # Now Hp has a true zero eigenvalue for the gauge direction;
            # add a small term along 1 to make it invertible.
            Hp -= np.outer(ones, ones) * np.abs(Hd).max()
            gp = g - g.mean()  # project gradient too
            try:
                delta = np.linalg.solve(-Hp, gp)
            except np.linalg.LinAlgError:
                break
            delta -= delta.mean()  # ensure zero-mean
            # backtracking line search on the concave objective psi
            step = 1.0
            improved = False
            for _ls in range(20):
                trial = th + step * delta
                trial -= trial.min()
                psi_new, _, _, _ = self.evaluate(trial, want_hess=False)
                if psi_new > psi - 1e-14:
                    th = trial
                    improved = True
                    break
                step *= 0.5
            if not improved:
                break
        # -----------------------------------------------------------------

        _, _, _, v = self.evaluate(th, want_hess=False)
        res = float(np.max(np.abs(v - self.target))) / self.target
        self.theta = th
        self.f = th[self.grp]
        self.residual = res
        self.volumes = v
        return self

    # ------------------------------------------------------------------
    # exact certification
    # ------------------------------------------------------------------
    def rationalise(self, max_den: int | None = None) -> list:
        """Snap the numeric solution to rationals with denominator dividing max_den."""
        if max_den is None:
            max_den = 4 * self.k * self.n
        return _rationalise(self.theta, max_den)

    def certify(self, theta_q):
        """Exact rational check of the equal-volume condition.

        Recomputes every representative cell in Fraction arithmetic (the
        combinatorics is taken from the numeric run, the arithmetic is exact)
        and returns (max deviation as a Fraction, per-orbit volumes, target).
        """
        return _certify_exact(self, theta_q)

    # ------------------------------------------------------------------
    # Walls on a chart boundary
    #
    # The cell routines clip each cell to its chart and attribute an edge lying
    # on that clip to site -1, so a wall sitting exactly on the locus where two
    # facets of dSigma^{n-1} meet is recorded by neither side.  It is not a
    # boundary of B -- B is closed -- so the wall is real and the Hessian is
    # short by it.  Such walls are not accidental: on the torus at odd k the
    # equal-volume cells have length vol(B)/N = 3/k, so for k odd a wall falls on
    # every vertex, and tr L comes out 3 short of its true value N.
    #
    # Costs agree on the shared locus (both charts restrict the same affine
    # function), so the owners there are exactly the sites attaining the minimum,
    # and a tie of two sites is a wall.  Its weight is the mean of the two
    # one-sided rates: the cell volume has a kink there, the rate being 1/a_A
    # from one side and 1/a_B from the other.
    # ------------------------------------------------------------------
    def _vertex_incidence(self) -> dict:
        """d = 1 only: vertex -> [(chart, endpoint in {0, 1}), ...]."""
        inc: dict = {}
        for chart in self.skel.charts:
            v0, v1 = chart.label
            inc.setdefault(v0, []).append((chart, 0))
            inc.setdefault(v1, []).append((chart, 1))
        return inc

    def boundary_walls(self, f: WeightsF, tol: float = 1e-9) -> list[tuple[int, int, float]]:
        """Walls the cell routines miss, as a list of (i, j, weight).

        Implemented for d = 1, where the shared loci are the vertices of
        dSigma^2.  For d >= 2 use `trace_L`, which falls back to differencing
        the (correct) cell volumes.
        """
        if self.d != 1:
            raise NotImplementedError("boundary_walls is d = 1 only")
        out = []
        for _, sides in sorted(self._vertex_incidence().items()):
            (chA, eA), (chB, _) = sides
            cost = chA.P[:, 0] * eA + chA.c + f  # cost at the vertex
            live = np.flatnonzero(cost <= cost.min() + tol)
            if len(live) < 2:
                continue  # cell continues, no wall
            for a in range(len(live)):
                for b in range(a + 1, len(live)):
                    i, j = int(live[a]), int(live[b])
                    aA = abs(chA.P[j, 0] - chA.P[i, 0])
                    aB = abs(chB.P[j, 0] - chB.P[i, 0])
                    if aA <= tol or aB <= tol:
                        continue
                    out.append((i, j, 0.5 * (chA.weight / aA + chB.weight / aB)))
        return out

    def trace_L(self, f: WeightsF | None = None, h: float = 1e-6) -> float:
        """tr L, with walls on chart boundaries included.

        For d = 1 the missing walls are added exactly; above that the trace is
        obtained by differencing single-site cell volumes, which sees every wall
        because it never refers to the chart decomposition.  Perturbing an S_n
        orbit instead would miss any wall between two sites of one orbit, both
        of whose sides then move together.
        """
        if f is None:
            f = self.theta[self.grp]
        if self.d == 1:
            total = 0.0
            for i in range(self.N):
                for chart in self.skel.charts:
                    _, _, hs = self._cell(chart, f, i, True)
                    if hs:
                        total += sum(hs.values())
            for _, _, w in self.boundary_walls(f):
                total += 2.0 * w  # w_ij and w_ji
            return float(total)

        self.ensure_ranks(range(self.N))
        total = 0.0
        for i in range(self.N):
            fp, fm = f.copy(), f.copy()
            fp[i] += h
            fm[i] -= h
            vp = sum(self._cell(ch, fp, i, False)[0] for ch in self.skel.charts)
            vm = sum(self._cell(ch, fm, i, False)[0] for ch in self.skel.charts)
            total -= (vp - vm) / (2.0 * h)
        return float(total)

    # ------------------------------------------------------------------
    def table(self) -> dict[tuple[int, ...], float]:
        """f(alpha) keyed by S_n orbit."""
        return {ky: float(self.theta[i]) for i, ky in enumerate(self.skel.keys)}
