#!/usr/bin/env python3
"""Exact algebraic form of the exponents at a given (n, k).

    python -m posture.exact.closed_form --n 4 --k 2
    python -m posture.exact.closed_form --n 3 --k 8
    python -m posture.exact.closed_form --n 4 --k 5 --no-solve
    python -m posture.exact.closed_form --n 4 --k 2 --backend sage

The numeric solver returns f as a float and `certify` can only confirm a
*rational* candidate, which above the torus does not exist.  This module
recovers what is actually true there: the exact polynomial system the exponents
satisfy, and -- when it is small enough -- its solution in radicals.

WHY THE SYSTEM IS POLYNOMIAL.  On a chart the cell of site i is

    Lag_i = { x : A x + b(theta) >= 0 },

with one row per competing site j plus the d+1 walls of the chart simplex.  The
rows of A are chi*(alpha_j - alpha_i) read in the chart coordinates, together
with the fixed simplex normals -- *none of which depend on theta*.  Only the
offsets move, and affinely:

    b_j(theta) = chi*(c_j - c_i) + theta_{g(j)} - theta_{g(i)} .

So a vertex of the cell, being the solution of d tight constraints
A_J y = -b_J(theta) with A_J constant and invertible, is an *affine* function of
theta; and the volume, a fixed signed sum of determinants over a fixed
triangulation, is a *polynomial* in theta of degree at most d.  Freezing the
combinatorics at the numeric solution therefore turns

    vol(Lag_alpha) = Vol(B)/N

into an exact system in Q[theta].  d = 1 makes it linear, hence rational
solutions -- that is the n = 3 floor law.  d = 2 makes it quadratic, hence the
quadratic irrationals at n = 4; d = 3 cubic, at n = 5.

The constraint assembly -- the site-vs-site rows, the simplex walls and the
candidate pruning -- is `posture.core.cells.cell_rows` / `simplex_walls` /
`candidate_sites` itself, so the combinatorics frozen here is exactly the one
the numeric backends solve.  Elimination of the unknowns is delegated to a
pluggable backend in `posture.exact.eliminate` (sympy in process, or a SageMath
subprocess).

WHY THE ANSWER IS TRUSTWORTHY.  Freezing the combinatorics is an assumption: it
holds only where the diagram keeps its topology, and a cell that is degenerate
at the solution can pick the wrong basis for a vertex.  Three checks guard it,
and `analyse` marks the result unverified rather than quietly reporting a wrong
formula:

  1. shift invariance -- the polynomials must be unchanged by
     theta -> theta + c, which they are only if every cell closed up correctly;
  2. agreement with the numeric solver at theta* itself;
  3. agreement at random perturbations of theta*, where the polynomials are
     extrapolating rather than interpolating, and where a wrongly pruned
     constraint or a mis-chosen vertex basis shows up.

Check 3 is the one with teeth, and it is compared against `LaguerreProblem.
evaluate`, which rebuilds every cell from the full constraint set.

SCOPE.  Building and checking the system is cheap and works for any (n, k) the
solver itself can reach.  *Solving* it in radicals is the part that does not
scale: M-1 unknowns after gauge fixing, and Groebner elimination blows up
quickly, so exact solving is attempted only up to --max-unknowns (default 4:
n=4 k=5 takes ~25 s there, and the next level up is a wall).
Beyond that the verified system is still the useful artifact and is printed for
use in a full CAS.
"""

from __future__ import annotations

import argparse
import itertools
from fractions import Fraction
from typing import Any

import numpy as np
import sympy as sp

from ..core.cells import candidate_sites, cell_rows, simplex_walls
from ..core.polytope import reduce_constraints
from ..solver.laguerre import LaguerreProblem
from .eliminate import EliminationBackend, get_backend, system_degree

__all__ = [
    "analyse",
    "equal_volume_system",
    "solve_system",
    "verify_polynomials",
    "volume_polynomials",
]


def _rat(x) -> sp.Rational:
    """Exact Rational from a value that is meant to be exact anyway."""
    fr = Fraction(x).limit_denominator(10**9)
    return sp.Rational(fr.numerator, fr.denominator)


def _require_solved(P: LaguerreProblem) -> None:
    """The exact system is frozen at theta*, so the problem must be solved."""
    if getattr(P, "residual", None) is None:
        raise RuntimeError(
            "the LaguerreProblem is not solved (theta unset): call P.solve() "
            "before building the exact system -- the cell combinatorics is "
            "frozen at theta*, and garbage in is a wrong polynomial system out"
        )


def _chart_exact(P, chart):
    """Chart data as exact Rationals, mirroring skeleton.FlatSkeleton._chart."""
    v = chart.label
    chi = _rat(P.chi)
    S = P.sites
    Pq, cq = [], []
    for j in range(P.N):
        base = int(S[j, v[0]])
        Pq.append([chi * (int(S[j, t]) - base) for t in v[1:]])  # pyrefly: ignore[unsupported-operation]
        cq.append(chi * base)  # pyrefly: ignore[unsupported-operation]
    return Pq, cq


def _dedupe_vertices(V, tol=1e-9):
    out = []
    for v in V:
        if not any(np.linalg.norm(v - u) <= tol for u in out):
            out.append(v)
    return np.array(out) if out else np.zeros((0, V.shape[1]))


def _vertex_basis(A, b, y, d, tol=1e-8):
    """A d-subset of constraints tight at y with A_J invertible.

    Degenerate vertices admit several; the best-conditioned one is taken and
    the perturbation check in `verify_polynomials` is what catches a bad pick.
    """
    s = A @ y + b
    tight = np.flatnonzero(np.abs(s) <= tol * max(1.0, float(np.abs(s).max())))
    best = None
    for J in itertools.combinations(tight.tolist(), d):
        det = abs(float(np.linalg.det(A[list(J)])))
        if det > 1e-9 and (best is None or det > best[0]):
            best = (det, J)
    return list(best[1]) if best else None


def _cell_polynomial(P, chart, i, w, theta_star, Pq, cq):
    """Exact volume of the cell of site i on `chart`, as a polynomial in w."""
    d = P.d
    f_star = theta_star[P.grp]

    # constraint assembly is shared with the numeric cell backends
    A_all, b_all = cell_rows(chart, f_star, i)
    Asx, bsx = simplex_walls(d)
    cand, _ = candidate_sites(chart.simplex, A_all, b_all, i, tol=1e-9)

    A = np.vstack([Asx, A_all[cand]])
    b = np.concatenate([bsx, b_all[cand]])
    _, V = reduce_constraints(A, b)
    V = _dedupe_vertices(V)
    if len(V) < d + 1:
        return sp.Integer(0)

    ns = d + 1

    def sym_row(t):
        if t < ns:
            return [sp.Integer(int(x)) for x in Asx[t]], sp.Integer(int(bsx[t]))
        j = int(cand[t - ns])
        arow = [Pq[j][t] - Pq[i][t] for t in range(d)]
        brow = (cq[j] - cq[i]) + (w[int(P.grp[j])] - w[int(P.grp[i])])
        return arow, brow

    cache: dict[tuple, sp.Matrix] = {}

    def sym_vertex(y):
        J = _vertex_basis(A, b, y, d)
        if J is None:
            raise RuntimeError("no invertible tight basis at a cell vertex")
        key = tuple(J)
        if key not in cache:
            rows = [sym_row(t) for t in J]
            M = sp.Matrix([r[0] for r in rows])
            rhs = sp.Matrix([[-r[1]] for r in rows])
            cache[key] = M.LUsolve(rhs)
        return cache[key]

    weight = _rat(chart.weight)

    if d == 1:
        order = np.argsort(V[:, 0])
        lo, hi = V[order[0]], V[order[-1]]
        return sp.expand((sym_vertex(hi)[0] - sym_vertex(lo)[0]) * weight)  # pyrefly: ignore[unsupported-operation]

    from scipy.spatial import ConvexHull

    hull = ConvexHull(V)
    v0 = V[0]
    s0 = sym_vertex(v0)
    total = sp.Integer(0)
    fact = sp.factorial(d)
    for simp in hull.simplices:
        pts = V[simp]
        sign = np.sign(np.linalg.det(pts - v0))
        if sign == 0:
            continue  # facet through the apex
        cols = [sym_vertex(p) - s0 for p in pts]
        det = sp.Matrix.hstack(*cols).det()
        total += sp.Integer(int(sign)) * det
    return sp.expand(total / fact * weight)  # pyrefly: ignore[unsupported-operation]


def volume_polynomials(P, w):
    """Exact vol(Lag_alpha) per orbit representative, as polynomials in w."""
    _require_solved(P)
    vols = [sp.Integer(0)] * P.M
    for chart in P.skel.charts:
        Pq, cq = _chart_exact(P, chart)
        for r, i in enumerate(P.reps):
            vols[r] += _cell_polynomial(P, chart, int(i), w, P.theta, Pq, cq)
    return [sp.expand(v) for v in vols]


def verify_polynomials(P, vols, w, scales=(1e-4, 1e-3, 1e-2), trials=8, seed=0):
    """Check the polynomials against the solver.

    First shift invariance, then agreement at theta* and at random
    perturbations of it.
    """
    c = sp.Symbol("_c")
    shift_ok = all(sp.expand(v.subs({wi: wi + c for wi in w}) - v) == 0 for v in vols)

    fns = [sp.lambdify(tuple(w), v, "math") for v in vols]

    def dev(theta):
        _, _, _, vnum = P.evaluate(np.asarray(theta, float), want_hess=False)
        vsym = [float(fn(*theta)) for fn in fns]
        return max(abs(a - b) for a, b in zip(vnum, vsym, strict=True))

    rng = np.random.default_rng(seed)
    at_star = dev(P.theta)
    perturbed = {}
    for sc in scales:
        perturbed[sc] = max(dev(P.theta + rng.normal(size=P.M) * sc) for _ in range(trials))
    return dict(
        shift_invariant=shift_ok,
        at_solution=at_star,
        perturbed=perturbed,
        ok=shift_ok and at_star < 1e-9 and perturbed[scales[0]] < 1e-9,
    )


def equal_volume_system(P, vols, w):
    """(equations, unknowns, gauge_index, target) after fixing theta_g = 0."""
    target = _rat(P.skel.volB) / sp.Integer(P.N)  # pyrefly: ignore[unsupported-operation]
    gauge = int(np.argmin(P.theta))
    sub = {w[gauge]: sp.Integer(0)}
    eqs = [sp.expand(v.subs(sub) - target) for v in vols]
    unknowns = [w[r] for r in range(P.M) if r != gauge]
    return eqs, unknowns, gauge, target


def solve_system(
    eqs,
    unknowns,
    reference,
    radicals: bool = True,
    backend: str | EliminationBackend = "auto",
):
    """Exact values for the branch nearest the numeric `reference`.

    Returns {"values": {symbol: exact}, "minpolys": {symbol: Poly | None}}, or
    None if nothing could be recovered.  The elimination itself runs on the
    requested `backend` ("auto" prefers SageMath when available, else sympy);
    see `posture.exact.eliminate`.
    """
    return get_backend(backend).solve(eqs, unknowns, reference, radicals=radicals)


def analyse(
    n: int,
    k: int,
    chi: float = 2.0,
    tol: float = 1e-13,
    solve: bool = True,
    max_unknowns: int = 4,
    seed: int = 0,
    verbose: bool = True,
    backend: str | EliminationBackend = "auto",
) -> dict:
    """Build, verify and (optionally) solve the exact system at level (n, k)."""
    P = LaguerreProblem(n, k, chi=chi).solve(tol=tol)
    w = list(sp.symbols(f"w0:{P.M}", real=True))

    vols = volume_polynomials(P, w)
    checks = verify_polynomials(P, vols, w, seed=seed)
    eqs, unknowns, gauge, target = equal_volume_system(P, vols, w)

    out: dict[str, Any] = dict(
        problem=P,
        symbols=w,
        volumes=vols,
        checks=checks,
        eqs=eqs,
        unknowns=unknowns,
        gauge=gauge,
        target=target,
        solutions=None,
    )

    if verbose:
        print(
            f"n={n}  k={k}  chi={P.chi:g}  d={P.d}   "
            f"sites N={P.N}   orbits M={P.M}   "
            f"solver residual {P.residual:.1e}"
        )
        print(
            f"Vol(B) = {_rat(P.skel.volB)}   "
            f"target = Vol(B)/N = {target}   (= {float(target):.12g})"
        )
        print(f"\nunknowns   (gauge: w{gauge} = 0, the numerically smallest)")
        for r, ky in enumerate(P.skel.keys):
            mark = "  [gauge = 0]" if r == gauge else ""
            print(
                f"  w{r} <- f{tuple(ky)}   multiplicity {int(P.counts[r])}"
                f"   numeric {P.theta[r]:.12g}{mark}"
            )

        print(f"\ncell volume polynomials   (degree <= d = {P.d}, exact in Q[w])")
        for r, ky in enumerate(P.skel.keys):
            print(f"  vol{tuple(ky)} = {sp.factor(vols[r])}")

        print(f"\nequal-volume system   (each vol = {target}, w{gauge} = 0)")
        for r, ky in enumerate(P.skel.keys):
            e = eqs[r]
            if not e.free_symbols:
                print(f"  {tuple(ky)}: identity ({'satisfied' if e == 0 else e})")
            else:
                print(f"  {tuple(ky)}: {sp.factor(e + target)} = {target}")

        print("\nchecks")
        print(
            f"  shift invariant theta -> theta + c ......... "
            f"{'ok' if checks['shift_invariant'] else 'FAILED'}"
        )
        print(f"  matches solver at theta* .................. {checks['at_solution']:.2e}")
        for sc, v in checks["perturbed"].items():
            print(f"  matches solver at theta* + N(0,{sc:g}) ...... {v:.2e}")
        if not checks["ok"]:
            print(
                "  -> combinatorics NOT stable; the system above is not "
                "trustworthy as an identity in theta, and is not solved"
            )
            if P.residual > 1e-6:
                print(
                    f"     cause: the numeric solve did not converge "
                    f"(residual {P.residual:.1e}), so the combinatorics was "
                    f"frozen at a non-solution.  This module can only be as "
                    f"good as the theta* it linearises around."
                )

    deg = system_degree(eqs, unknowns)
    out["degree"] = deg
    if verbose:
        note = (
            "  -> solution is rational" if deg <= 1 else "  -> solution is algebraic, not rational"
        )
        print(f"  system degree {deg} in {len(unknowns)} unknowns{note}")

    if solve and checks["ok"]:
        if deg > 1 and len(unknowns) > max_unknowns:
            if verbose:
                print(
                    f"\nnot solving: degree {deg} in {len(unknowns)} unknowns "
                    f"exceeds --max-unknowns {max_unknowns}; the verified "
                    f"system above is exact and can go to a full CAS"
                )
        else:
            be = get_backend(backend)
            if verbose:
                print(f"\nelimination backend: {be.name}")
            ref = [P.theta[r] for r in range(P.M) if r != gauge]
            sol = be.solve(eqs, unknowns, ref)
            out["solutions"] = sol
            if verbose:
                _report_solution(P, sol, unknowns, gauge, eqs)
    return out


def _pretty(v):
    """Denest and flatten a radical, keeping the value provably unchanged."""
    try:
        cand = sp.radsimp(sp.expand(sp.sqrtdenest(sp.simplify(v))))
        if abs(complex(sp.N(cand - v, 50))) < 1e-30:
            return cand
    except (TypeError, ValueError, AttributeError):
        pass
    return v


def _report_solution(P, sol, unknowns, gauge, eqs):
    if not sol:
        print("\nno exact solution recovered (system reported above is still exact)")
        return
    values = dict(sol["values"])
    values[sp.Symbol(f"w{gauge}", real=True)] = sp.Integer(0)
    x = sp.Symbol("x")
    print("\nexact solution")
    theta_exact = np.zeros(P.M)
    for r, ky in enumerate(P.skel.keys):
        sym = sp.Symbol(f"w{r}", real=True)
        val = _pretty(values[sym])
        theta_exact[r] = float(val)
        pad = " " * (len(str(tuple(ky))) + 5)
        mp = sol["minpolys"].get(sym)
        if val.is_Rational or not val.has(sp.CRootOf):
            print(f"  f{tuple(ky)} = {val}")
        else:
            print(
                f"  f{tuple(ky)} = algebraic of degree {mp.degree()}, "
                f"real root nearest theta* of the polynomial below"
            )
        print(f"{pad} = {float(val):.16g}")
        if mp is not None and mp.degree() >= 2:
            print(f"{pad}   minimal polynomial: {sp.Poly(mp.as_expr().subs(sym, x), x).as_expr()}")

    resid = max(float(abs(sp.N(e.subs(values), 40))) for e in eqs)
    print(f"  residual in the exact system: {resid:.3g}")

    # the decisive check: feed the exact root back to the numeric solver's own
    # cell machinery.  It routinely beats the theta the system was built from.
    _, _, _, v_ex = P.evaluate(theta_exact, want_hess=False)
    _, _, _, v_nu = P.evaluate(P.theta, want_hess=False)
    dev_ex = float(np.max(np.abs(v_ex - P.target)))
    dev_nu = float(np.max(np.abs(v_nu - P.target)))
    print(f"  max|vol - target| at the exact root ....... {dev_ex:.2e}")
    print(f"  max|vol - target| at the numeric theta* ... {dev_nu:.2e}")
    drift = float(np.max(np.abs(theta_exact - P.theta)))
    verdict = (
        "exact root is the better solution" if dev_ex <= dev_nu else "numeric theta* is closer"
    )
    print(f"  |theta_exact - theta*| = {drift:.1e}   ({verdict})")


def main():
    ap = argparse.ArgumentParser(
        description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter
    )
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--chi", type=float, default=2.0)
    ap.add_argument("--tol", type=float, default=1e-13)
    ap.add_argument(
        "--no-solve",
        dest="solve",
        action="store_false",
        help="build and verify the system but do not solve it",
    )
    ap.add_argument(
        "--max-unknowns", type=int, default=4, help="refuse exact solving above this many unknowns"
    )
    ap.add_argument("--seed", type=int, default=0, help="seed for the perturbation check")
    ap.add_argument(
        "--backend",
        default="auto",
        choices=["auto", "sympy", "sage"],
        help="elimination backend: sympy in process, sage as a subprocess "
        "(default auto: sage when available, else sympy)",
    )
    a = ap.parse_args()
    analyse(a.n, a.k, a.chi, a.tol, a.solve, a.max_unknowns, a.seed, backend=a.backend)


if __name__ == "__main__":
    main()
