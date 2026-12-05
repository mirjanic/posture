"""Ground-truth torus entries from the Tate curve, valid for every index.

`posture.exact.theta` computes L^2 norms and pairings of sections exactly.
Turning those into matrix entries needs one more step, and that step is where
a naive inversion fails: the ambient degree-k monomials span H^0(X, O(k)) but
are not independent, so the Gram matrix G over all of them is singular and H
cannot be its inverse. Restricting to the allowed monomials, which are a
basis, gives entries for allowed indices only, and continuing that formula to
forbidden ones predicts entries that grow with |psi| -- which measurement
rules out.

The canonical object is the Moore-Penrose pseudo-inverse,

    H = c G^+ ,   c fixed by max over the allowed diagonal = 1 .

For a forbidden gamma the pencil gives z^gamma = (3 psi)^{-p_j} z^{gamma*_j},
so its coefficient vector is (3 psi)^{-p_j} e_{gamma*}, and

    (G^+)_{gamma,gamma} ~ |3 psi|^{-2 p_j} / G_{gamma*,gamma*} ,

whence Psi(gamma) = C + 2 p_j - g(gamma*) = 2 p_j + f(gamma*): exactly the
reduction rule that `posture.analysis.offdiagonal.torus_exponent` implements,
with the cost carried as +2 p_j and minimised over routes. The pseudo-inverse
is therefore not a convention but the object the lattice construction has been
computing all along, and it agrees with balanced-metric measurements at k = 3.

G is built from the level-three theta series and factored through the allowed
basis, G = C^T G_A C with C = G_A^{-1} G_{A,full}, so the pseudo-inverse is

    G^+ = C^T (C C^T)^{-1} G_A^{-1} (C C^T)^{-1} C ,

which avoids an SVD of a singular matrix at high precision. Exponents come
from two evaluations of t = log|3 psi| and a finite difference; subleading
terms decay slowly for some entries, so use a large `t1`, `t2` when a value
looks off in the third decimal.

Raising `t1`, `t2` alone makes matters worse, and the default `dps=220` is only
adequate to about t = 14.  The Gram entries span e^{-2 t (max f - min f)}, so the
working precision has to grow with t: dps ~ 16 t is enough in practice.  At
k = 6 the allowed diagonal (6,0,0) has exponent 3/2 by the floor law, and
`entry_exponents` returns 1.384 at (t1,t2,dps) = (12,18,220), 1.4793 at
(20,30,300) and 1.50000000 at (14,20,340) or (16,22,380).  The failure is silent:
nothing raises, the numbers are simply wrong.  Validate against the floor law on
the allowed diagonal before trusting a run.
"""

from __future__ import annotations

import argparse
from typing import Any, cast

from ..core.monomials import compositions

__all__ = [
    "all_monomials",
    "balanced_matrix",
    "deformed_balanced_matrix",
    "entry_exponents",
    "gram",
    "prefactors",
]


def _mp(dps: int) -> Any:
    """The mpmath workhorse at `dps` decimal digits of precision.

    The return is an `mpmath.ctx_mp.MPContext`; annotated Any because mpmath
    builds that class's attributes dynamically, which static checkers cannot
    see.
    """
    from mpmath import mp

    mp.dps = dps
    return mp


def all_monomials(k: int) -> list[tuple[int, int, int]]:
    """Every degree-k monomial in three variables, allowed or forbidden.

    Thin n = 3 specialisation of `posture.core.monomials.compositions`, returned
    as a list of tuples (lexicographic order).

    Parameters
    ----------
    k : int
        Level (monomial degree).

    Returns
    -------
    list of tuple of int
    """
    return cast("list[tuple[int, int, int]]", list(compositions(k, 3)))


def _z_alpha(
    alpha: tuple[int, int, int],
    q: Any,
    mp: Any,
    cutoff: Any,
) -> dict[int, Any]:
    """z^alpha as {w-power: coefficient}, from the level-three thetas."""
    out = {0: mp.mpf(1)}
    for j in range(3):
        th = {3 * m + j: q ** (mp.mpf(3) * (mp.mpf(3 * m + j) / 3) ** 2 / 2) for m in range(-9, 10)}
        for _ in range(alpha[j]):
            new: dict[int, Any] = {}
            for P, c in out.items():
                for P2, c2 in th.items():
                    v = c * c2
                    if v > cutoff:
                        new[P + P2] = new.get(P + P2, mp.mpf(0)) + v
            out = new
    return out


def gram(
    k: int,
    T: Any,
    sites: list[tuple[int, int, int]],
    mp: Any,
    cutoff: Any,
) -> Any:
    """<z^a, z^b> under the flat metric; the fibre integral matches w-powers."""
    q = mp.exp(-T)
    A = [_z_alpha(a, q, mp, cutoff) for a in sites]
    powers = sorted({P for a in A for P in a})
    J = {
        P: mp.quad(lambda s, P=P: mp.exp(-2 * T * s * P - 3 * k * T * s * s), [0, 1])
        for P in powers
    }
    G = mp.matrix(len(sites), len(sites))
    for i in range(len(sites)):
        for j in range(i, len(sites)):
            v = sum(A[i].get(P, 0) * A[j].get(P, 0) * J[P] for P in powers)
            G[i, j] = G[j, i] = v
    return G


def _pseudoinverse_factors(
    k: int, t: float, dps: int
) -> tuple[Any, list[tuple[int, int, int]], list[int], Any, Any]:
    """The shared factors of the pseudo-inverse assembly.

    Builds the Gram matrix G over every degree-k monomial at log|3 psi| = t
    and returns (mp, S, idx, C, H_allowed) with S the monomial list, idx the
    positions of the allowed monomials in S, C = G_A^{-1} G_{A,full}, and

        H_allowed = (C C^T)^{-1} G_A^{-1} (C C^T)^{-1} ,

    so that G^+ = C^T H_allowed C.  Both `balanced_matrix` and
    `deformed_balanced_matrix` assemble H as X^T H_allowed X for their own
    coefficient matrix X.
    """
    mp = _mp(dps)
    S = all_monomials(k)
    idx = [i for i, g in enumerate(S) if min(g) == 0]
    G = gram(k, 3 * mp.mpf(t), S, mp, mp.mpf(10) ** (-dps + 10))
    GA = mp.matrix(len(idx), len(idx))
    for r, i in enumerate(idx):
        for c, j in enumerate(idx):
            GA[r, c] = G[i, j]
    GAf = mp.matrix(len(idx), len(S))
    for r, i in enumerate(idx):
        for j in range(len(S)):
            GAf[r, j] = G[i, j]
    C = GA**-1 * GAf
    CCt = C * C.T
    H_allowed = CCt**-1 * GA**-1 * CCt**-1
    return mp, S, idx, C, H_allowed


def balanced_matrix(k: int, t: float, dps: int = 220) -> tuple[list, Any]:
    """H = G^+ at log|3 psi| = t, over every degree-k monomial.

    Parameters
    ----------
    k : int
        Level.
    t : float
        log|3 psi|; larger is deeper into the LCSL.
    dps : int
        mpmath decimal precision.

    Returns
    -------
    (list, mpmath.matrix)
        The monomial list S (rows/columns of H) and H itself.
    """
    _, S, _, C, H_allowed = _pseudoinverse_factors(k, t, dps)
    return S, C.T * H_allowed * C


def deformed_balanced_matrix(k: int, t: float, extra=None, dps: int = 220) -> tuple[list, Any]:
    """H matrix over every degree-k monomial under torus deformation `extra`.

    The pencil gains the terms `extra` as (monomial, coefficient) pairs; each
    section is reduced to the allowed basis with the deformed relation and H
    is assembled from the resulting coefficient matrix.

    Parameters
    ----------
    k : int
        Level.
    t : float
        log|3 psi|.
    extra : iterable of (tuple, coefficient), optional
        Extra pencil terms; None reduces to `balanced_matrix`.
    dps : int
        mpmath decimal precision.

    Returns
    -------
    (list, mpmath.matrix)
        The monomial list S (rows/columns of H) and H itself.
    """
    if not extra:
        return balanced_matrix(k, t, dps)

    from ..analysis.reduction import dwork_pencil, reduce_section

    mp, S, idx, _, H_allowed = _pseudoinverse_factors(k, t, dps)

    pencil = dwork_pencil(3, extra=extra)

    psi_val = mp.exp(mp.mpf(t)) / mp.mpf(3)
    c_val = mp.mpf(3) * psi_val

    allowed_row: dict[tuple[int, ...], int] = {S[i]: r for r, i in enumerate(idx)}
    coeffs_matrix = mp.matrix(len(idx), len(S))
    for col, g in enumerate(S):
        R = reduce_section(g, pencil.monomials, pencil.coefficients, 3)
        for target, cost_dict in R.items():
            row = allowed_row[target]
            for cost, coef in cost_dict.items():
                if isinstance(coef, complex):
                    c_num = mp.mpc(coef.real, coef.imag)
                else:
                    c_num = mp.mpf(float(coef))
                coeffs_matrix[row, col] += c_num * (c_val ** (-cost))

    return S, coeffs_matrix.T * H_allowed * coeffs_matrix


def entry_exponents(k: int, t1: float = 12, t2: float = 18, dps: int = 220) -> dict:
    """Decay exponent of every entry, gauged so the allowed diagonal peaks at 1.

    Finite difference of log|H_ij| between t1 and t2; entries that vanish at
    either evaluation are reported as None (absent from the output).

    Parameters
    ----------
    k : int
        Level.
    t1, t2 : float
        The two values of log|3 psi| differenced.
    dps : int
        mpmath decimal precision.

    Returns
    -------
    dict
        {(alpha, beta): exponent} over pairs alpha <= beta.
    """
    mp = _mp(dps)
    S, H1 = balanced_matrix(k, t1, dps)
    _, H2 = balanced_matrix(k, t2, dps)
    dt = mp.mpf(t2) - mp.mpf(t1)

    def ex(i: int, j: int):
        if abs(H1[i, j]) == 0 or abs(H2[i, j]) == 0:
            return None
        return -(mp.log(abs(H2[i, j])) - mp.log(abs(H1[i, j]))) / dt

    diag = [ex(i, i) for i, g in enumerate(S) if min(g) == 0]
    c0 = min(x for x in diag if x is not None)
    out = {}
    for i, a in enumerate(S):
        for j, b in enumerate(S):
            if i > j:
                continue
            v = ex(i, j)
            if v is not None:
                out[(a, b)] = float(v - c0)
    return out


def prefactors(k: int, t1: float = 10, t2: float = 16, dps: int = 200) -> dict:
    """Leading amplitude of every entry, and its drift in t.

    With H gauged so the allowed diagonal peaks at 1, an entry behaving as
    A |3 psi|^{-Psi} has amplitude A independent of t, while one carrying a
    (log|3 psi|)^{-c} factor has A proportional to t^{-c}.

    Parameters
    ----------
    k : int
        Level.
    t1, t2 : float
        The two values of log|3 psi| at which the amplitude is measured.
    dps : int
        mpmath decimal precision.

    Returns
    -------
    dict
        {(alpha, beta): (A at t1, A at t2, fitted c)}, so a constant
        prefactor shows as c = 0.
    """
    mp = _mp(dps)
    from ..analysis.offdiagonal import torus_exponent

    out = {}
    amps = {}
    for t in (t1, t2):
        S, H = balanced_matrix(k, t, dps)
        ref = max(abs(H[i, i]) for i, g in enumerate(S) if min(g) == 0)
        for i, a in enumerate(S):
            for j, b in enumerate(S):
                if i > j or abs(H[i, j]) == 0:
                    continue
                psi = torus_exponent(k, a, b)
                if psi is None:
                    continue
                A = abs(H[i, j]) / ref * mp.exp(mp.mpf(t) * mp.mpf(psi.numerator) / psi.denominator)
                amps.setdefault((a, b), {})[t] = A
    for key, d in amps.items():
        if len(d) < 2:
            continue
        A1, A2 = d[t1], d[t2]
        c = -(mp.log(A2) - mp.log(A1)) / (mp.log(mp.mpf(t2)) - mp.log(mp.mpf(t1)))
        out[key] = (float(A1), float(A2), float(c))
    return out


def main(argv: list[str] | None = None) -> None:
    """Command-line entry point: Tate exponents (or prefactors) at level --k."""
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--k", type=int, required=True)
    ap.add_argument("--t1", type=float, default=12)
    ap.add_argument("--t2", type=float, default=18)
    ap.add_argument("--dps", type=int, default=220)
    ap.add_argument("--prefactors", action="store_true")
    a = ap.parse_args(argv)

    from ..analysis.offdiagonal import torus_exponent

    if a.prefactors:
        from ..analysis.offdiagonal import entry_exponent
        from ..solver.laguerre import LaguerreProblem

        P = LaguerreProblem(3, a.k).solve(tol=1e-12)
        print(f"  {'entry':>26} {'Psi':>6} {'A(t1)':>9} {'A(t2)':>9} {'log pow':>8}  lattice")
        for (x, y), (A1, A2, c) in sorted(
            prefactors(a.k, a.t1, a.t2, a.dps).items(),
            key=lambda kv: float(torus_exponent(a.k, *kv[0]) or 0),
        ):
            r = entry_exponent(P, x, y) if (min(x) == 0 and min(y) == 0) else {}
            lp = r.get("prefactor")
            cd = r.get("codim")
            lat = (
                "--"
                if lp is None and cd is None
                else f"A={float(lp):.3g}"
                if lp is not None
                else f"codim={cd}"
            )
            print(
                f"  {str(x) + ' ' + str(y):>26} {torus_exponent(a.k, x, y)!s:>6} "
                f"{A1:9.5f} {A2:9.5f} {c:8.4f}  {lat}"
            )
        return

    for (x, y), v in sorted(entry_exponents(a.k, a.t1, a.t2, a.dps).items(), key=lambda kv: kv[1]):
        lat = torus_exponent(a.k, x, y)
        mark = "" if lat is None or abs(float(lat) - v) < 5e-3 else "   <-- differs"
        print(f"  {x!s:>12} {y!s:>12}  tate={v:+8.4f}  lattice={lat}{mark}")


if __name__ == "__main__":
    main()
