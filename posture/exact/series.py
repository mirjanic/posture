"""An exact torus algorithm: invert the Gram matrix over a series ring.

Every closed form in `posture.analysis.offdiagonal` is a min-plus statement --
pick the cheapest route -- and that is exactly why they miss the off-ray
entries.
Within a residue block the inverse involves cancellations between routes, so
no purely tropical rule can reproduce it; the coefficients have to be carried
along.

They can be, exactly. The fibre integral factors as J(P) = exp(T P^2/3k) W(P)
with W common to every entry, so each Gram entry is a Puiseux series in
x = |3 psi|^-1 with integer coefficients,

    G_ab  ~  sum over matched P, and over configurations r, r', of
             m_r m_r'  x^{ (sum N^2 + sum N'^2)/2 - P^2/k } ,

the multiplicities being multinomials over the interchangeable copies of each
theta_j. Truncated series with Fraction coefficients then support exact
Gauss-Jordan, and

    H = c C^T (C C^T)^-1 G_A^-1 (C C^T)^-1 C ,   C = G_A^-1 G_{A,full}

is the pseudo-inverse over that ring. No floating point anywhere.

Both factors matter. Inverting G_A alone gives every on-ray entry correctly
and misses the off-ray ones by exactly one power of |3 psi| at k = 3, 4, 5 --
the (C C^T)^-1 factors, which carry the coupling through the forbidden
monomials, supply precisely that.

Scope, cross-checked against the lattice closed forms and the numerical Tate
baseline (posture.exact.tate). At k = 3 all 22 entries agree with both. At k = 5 every on-ray
entry is exact. At k = 4 the off-ray entries are exact and agreement with
Tate holds on every resolved entry, but three off-diagonal entries carrying a
forbidden index give 2 where the lattice gives 9/4 and Tate gives 2.2502 --
so this route is the odd one out there and is the one to distrust.

The cause of that defect is not yet found. Four candidates have been tested
and eliminated:

  - truncation depth: stable under TRUNC 14 -> 22 and W 4 -> 6;
  - the series construction: `gram_series` agrees with the numerical Gram
    matrix on those very pairs, to the accuracy of the two-point fit;
  - the Neumann depth in `sinv`, which was genuinely too shallow at small
    exponent steps -- fixed, and it did not move them;
  - relative truncation, which was genuinely wrong and is now absolute --
    also fixed, and it did not move them either.

A fifth was refuted: the construction assumes the fibre factor W(P) is common
to every entry, which would fail if a dominant Gaussian centre -P/(3k) fell
outside [0,1]. Every entry has centres outside it, correct ones included, and
they are meaningless anyway since shifting all N by 3 and sigma by -3 is a
symmetry.

What is known is that the leading coefficient there is -1/1331, two orders
below its neighbours, which is the signature of a cancellation that fails to
complete.
"""

from __future__ import annotations

import math
from collections import Counter
from fractions import Fraction
from fractions import Fraction as Fr
from functools import cache
from itertools import combinations_with_replacement, product
from typing import cast

from ..core.monomials import allowed_sites as _allowed_sites
from ..core.monomials import compositions

__all__ = [
    "TRUNC",
    "SeriesRing",
    "config",
    "entries",
    "gram_series",
    "pseudo_entries",
    "trunc",
]

#: depth kept beyond the leading exponent of the problem
TRUNC = Fr(14)

#: A truncated Puiseux series: {exponent: coefficient}, both Fraction.
type Series = dict[Fraction, Fraction]

# Truncation must be ABSOLUTE, not relative to each product's own leading
# term.  Gauss-Jordan subtracts series whose leading terms cancel; the result
# then starts deeper, and a relative cutoff silently retains less and less
# accurate depth.  That is invisible to raising TRUNC, because the loss is
# proportional.


class SeriesRing:
    """Truncated Puiseux arithmetic over the rationals.

    Series are dicts {exponent: coefficient} with Fraction keys and values.
    Every operation drops terms beyond the cutoff: the absolute exponent
    `abs_cut` when given (the correct choice for matrix inversion, where
    intermediate series start deeper than the inputs), otherwise the
    product's own leading term plus `TRUNC`.

    Parameters
    ----------
    abs_cut : Fraction, optional
        Absolute cutoff exponent shared by every operation of the ring.
        `pseudo_entries` sets it to the leading exponent of the problem plus
        TRUNC; left None, each product truncates relative to its own leading
        term.
    """

    def __init__(self, abs_cut: Fraction | None = None) -> None:
        self.abs_cut = abs_cut

    def mul(self, u: Series, v: Series, cut: Fraction | None = None) -> Series:
        """Truncated product of two series.

        Parameters
        ----------
        u, v : Series
            The factors.
        cut : Fraction, optional
            Override cutoff; defaults to the ring's absolute cutoff, or the
            relative one when the ring has none.

        Returns
        -------
        Series
        """
        if not u or not v:
            return {}
        if cut is None:
            cut = self.abs_cut if self.abs_cut is not None else min(u) + min(v) + TRUNC
        out: Series = {}
        for e1, c1 in u.items():
            if e1 > cut:
                continue
            for e2, c2 in v.items():
                e = e1 + e2
                if e <= cut:
                    out[e] = out.get(e, 0) + c1 * c2
        return {e: c for e, c in out.items() if c}

    @staticmethod
    def sub(u: Series, v: Series) -> Series:
        """Truncated difference of two series (subtraction loses no depth).

        Parameters
        ----------
        u, v : Series
            The operands.

        Returns
        -------
        Series
        """
        out = dict(u)
        for e, c in v.items():
            out[e] = out.get(e, 0) - c
        return {e: c for e, c in out.items() if c}

    @staticmethod
    def sum(terms: list[Series]) -> Series:
        """Truncated sum of a list of series.

        Parameters
        ----------
        terms : list of Series
            The summands.

        Returns
        -------
        Series
        """
        out: Series = {}
        for s in terms:
            for e, c in s.items():
                out[e] = out.get(e, 0) + c
        return {e: c for e, c in out.items() if c}

    def inv(self, u: Series) -> Series:
        """1/u as a truncated series, by the Neumann series of the remainder.

        Parameters
        ----------
        u : Series
            Nonzero series.

        Returns
        -------
        Series
        """
        lo = min(u)
        a0 = u[lo]
        rest = {e - lo: c / a0 for e, c in u.items() if e != lo}
        if self.abs_cut is not None:
            rest = {e: c for e, c in rest.items() if e <= self.abs_cut - lo}
        # 1/(1+r) = 1 - r + r^2 - ...
        cut = (self.abs_cut - lo) if self.abs_cut is not None else TRUNC
        res: Series = {Fr(0): Fr(1)}
        term: Series = {Fr(0): Fr(1)}
        n = 0
        # iterate until the term clears the truncation depth: a fixed term
        # count is not enough, since the exponent step can be as small as 1/k
        # and the series then needs k*TRUNC terms to reach it
        while term and n < 400:
            n += 1
            term = self.mul(term, rest, cut)
            if not term or min(term) > cut:
                break
            for e, c in term.items():
                res[e] = res.get(e, 0) + ((-1) ** n) * c
        res = {e: c for e, c in res.items() if c}
        return {e - lo: c / a0 for e, c in res.items()}

    def invert(self, mat: list[list[Series]]) -> list[list[Series]]:
        """Gauss-Jordan inverse over the series ring; mat[i][j] is a dict.

        Parameters
        ----------
        mat : list of list of Series
            Square matrix of series.

        Returns
        -------
        list of list of Series
        """
        n = len(mat)
        A = [[dict(mat[i][j]) for j in range(n)] for i in range(n)]
        eye: list[list[Series]] = [
            [({Fr(0): Fr(1)} if i == j else {}) for j in range(n)] for i in range(n)
        ]
        for col in range(n):
            piv = next(r for r in range(col, n) if A[r][col])
            A[col], A[piv] = A[piv], A[col]
            eye[col], eye[piv] = eye[piv], eye[col]
            iv = self.inv(A[col][col])
            A[col] = [self.mul(iv, x) for x in A[col]]
            eye[col] = [self.mul(iv, x) for x in eye[col]]
            for r in range(n):
                if r == col or not A[r][col]:
                    continue
                f = dict(A[r][col])
                A[r] = [self.sub(A[r][j], self.mul(f, A[col][j])) for j in range(n)]
                eye[r] = [self.sub(eye[r][j], self.mul(f, eye[col][j])) for j in range(n)]
        return eye

    def matmul(self, A: list[list[Series]], B: list[list[Series]]) -> list[list[Series]]:
        """Matrix product over the series ring.

        Parameters
        ----------
        A, B : list of list of Series
            Conformable matrices of series.

        Returns
        -------
        list of list of Series
        """
        n, m, p = len(A), len(B), len(B[0])
        return [
            [self.sum([self.mul(A[i][t], B[t][j]) for t in range(m)]) for j in range(p)]
            for i in range(n)
        ]


def _class_data(m: int, j: int, W: int = 3) -> dict[tuple[int, int], int]:
    """For m interchangeable copies of theta_j: {(sum N, sum N^2): multiplicity}."""
    vals = [j + 3 * i for i in range(-W, W + 1)]
    out: dict[tuple[int, int], int] = {}
    for ms in combinations_with_replacement(vals, m):
        S, S2 = sum(ms), sum(v * v for v in ms)
        # multinomial count of orderings
        cnt = math.factorial(m)
        for v in Counter(ms).values():
            cnt //= math.factorial(v)
        out[(S, S2)] = out.get((S, S2), 0) + cnt
    return out


@cache
def config(gamma: tuple[int, int, int], W: int = 3) -> dict[int, dict[int, int]]:
    """{P: {sum N^2: multiplicity}} over all configurations of z^gamma.

    Parameters
    ----------
    gamma : tuple of int
        Monomial exponent.
    W : int
        Window half-width: theta summation indices range over j + 3i for
        |i| <= W.

    Returns
    -------
    dict
    """
    parts = [_class_data(gamma[j], j, W) for j in range(3)]
    out: dict[int, dict[int, int]] = {}
    for a, b, c in product(*[p.items() for p in parts]):
        P = a[0][0] + b[0][0] + c[0][0]
        S2 = a[0][1] + b[0][1] + c[0][1]
        mult = a[1] * b[1] * c[1]
        out.setdefault(P, {})[S2] = out.setdefault(P, {}).get(S2, 0) + mult
    return out


def gram_series(k: int, a: tuple[int, int, int], b: tuple[int, int, int], W: int = 3) -> Series:
    """{exponent: coefficient} for G_ab, the exponent measured in |3 psi|.

    Parameters
    ----------
    k : int
        Level.
    a, b : tuple of int
        Monomial exponents of the pairing.
    W : int
        Theta window half-width.

    Returns
    -------
    Series
    """
    A, B = config(tuple(a), W), config(tuple(b), W)
    s: Series = {}
    for P, da in A.items():
        db = B.get(P)
        if db is None:
            continue
        for S2a, ma in da.items():
            for S2b, mb in db.items():
                e = Fr(S2a + S2b, 2) - Fr(P * P, k)
                s[e] = s.get(e, Fr(0)) + Fr(ma * mb)
    return {e: Fr(c) for e, c in s.items() if c}


def trunc(s: Series, lead: Fraction | None = None) -> Series:
    """Drop terms deeper than `lead` + TRUNC (default lead: the minimum).

    Parameters
    ----------
    s : Series
        The series.
    lead : Fraction, optional
        Reference exponent; defaults to the series' own leading exponent.

    Returns
    -------
    Series
    """
    if not s:
        return s
    lo = lead if lead is not None else min(s)
    return {e: c for e, c in s.items() if c and e <= lo + TRUNC}


def entries(k: int, W: int = 3) -> dict[tuple[tuple[int, int, int], tuple[int, int, int]], tuple]:
    """H = c G_A^{-1} over the allowed monomials only, exactly, as series.

    Gauged so the largest diagonal entry of the inverse has exponent 0.

    Parameters
    ----------
    k : int
        Level.
    W : int
        Theta window half-width.

    Returns
    -------
    dict
        {(alpha, beta): (leading exponent, leading coefficient)}.
    """
    ring = SeriesRing()
    S = [cast("tuple[int, int, int]", tuple(int(x) for x in a)) for a in _allowed_sites(3, k)]
    n = len(S)
    M = [[gram_series(k, S[i], S[j], W) for j in range(n)] for i in range(n)]
    Inv = ring.invert(M)
    # gauge: H = c G^-1 with max allowed diagonal = 1
    diag = [min(Inv[i][i]) for i in range(n)]
    C = -min(diag)  # exponent of the largest diagonal entry of G^-1
    out = {}
    for i in range(n):
        for j in range(i, n):
            e = Inv[i][j]
            if not e:
                continue
            lo = min(e)
            out[(S[i], S[j])] = (lo + C, e[lo])
    return out


def pseudo_entries(
    k: int, W: int = 3
) -> dict[tuple[tuple[int, int, int], tuple[int, int, int]], tuple]:
    """H = c G^+ over every degree-k monomial, exactly, as series.

    The pseudo-inverse G^+ = C^T (C C^T)^{-1} G_A^{-1} (C C^T)^{-1} C with
    C = G_A^{-1} G_{A,full}; see the module docstring for scope and for the
    unresolved defect at k = 4.

    Parameters
    ----------
    k : int
        Level.
    W : int
        Theta window half-width.

    Returns
    -------
    dict
        {(alpha, beta): (leading exponent, leading coefficient)}.
    """
    S = cast("list[tuple[int, int, int]]", list(compositions(k, 3)))
    A = [cast("tuple[int, int, int]", tuple(int(x) for x in a)) for a in _allowed_sites(3, k)]
    n, N = len(A), len(S)
    GA = [[gram_series(k, A[i], A[j], W) for j in range(n)] for i in range(n)]
    # the absolute cutoff of the problem: the leading exponent plus TRUNC
    lead = min(min(c) for row in GA for c in row if c)
    ring = SeriesRing(abs_cut=lead + TRUNC)
    GAf = [[gram_series(k, A[i], S[j], W) for j in range(N)] for i in range(n)]
    GAi = ring.invert(GA)
    C = ring.matmul(GAi, GAf)  # n x N
    Ct = [[C[i][j] for i in range(n)] for j in range(N)]
    CCt = ring.matmul(C, Ct)  # n x n
    CCi = ring.invert(CCt)
    M = ring.matmul(ring.matmul(CCi, GAi), CCi)  # n x n
    P = ring.matmul(ring.matmul(Ct, M), C)  # N x N
    diag = [min(P[i][i]) for i in range(N) if min(S[i]) == 0 and P[i][i]]
    Cg = -min(diag)
    out = {}
    for i in range(N):
        for j in range(i, N):
            e = P[i][j]
            if not e:
                continue
            lo = min(e)
            out[(S[i], S[j])] = (lo + Cg, e[lo])
    return out
