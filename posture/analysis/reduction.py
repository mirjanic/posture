"""Reduction of forbidden sections for a pencil sum_i z_i^n - c prod z + extra.

The extra terms are more constrained than they look, and that fixes the shape
of the algorithm.

On the interior of the facet {y_j = 0} of B the tropical minimum
min_m (m.y + d_m) is attained by z_j^n and by prod z, both giving 0.  An extra
monomial m of degree n has m.y = sum_i m_i y_i > 0 there unless every i in its
support has y_i = 0, which needs |supp m| coordinates to vanish and so happens
only on a wall.  Hence extra terms never tie on a facet interior.  Checked in
`pencils`: adding them leaves the facet count, the wall count and every ray
unchanged.

So the allowed diagonal, the skeleton, the site set and the selection rule are
all insensitive to the extra terms -- they are properties of the limit.  What
the extra terms do change is the reduction of forbidden indices, because that
uses the relation itself:

    prod z = c^{-1} P(z),    P = sum_i z_i^n + sum_extra a_m z^m ,

so one reduction step is z^gamma = c^{-1} sum_m a_m z^{gamma - 1 + m}, costing
one power of c and branching over every monomial of P.  Iterating until the
minimal entry is zero expresses z^gamma in the allowed basis as a sum of terms
carrying integer costs and coefficients polynomial in the a_m.  For the pure
Dwork pencil the coefficients are multinomials in 1 and the count of routes is
the prefactor; with extra terms they are not, and the prefactor becomes a
weighted sum.

An entry then has

    Phi(gamma, delta) = min over route pairs of
        [ cost_gamma + cost_delta + Phi_allowed(target_gamma, target_delta) ] ,

with the prefactor the sum of coeff_gamma * conj(coeff_delta) * A_allowed over
the route pairs attaining it.  Distinct target pairs carry distinct fibre
characters and do not interfere, which is why the sum is over pairs rather than
a modulus of a sum; on the diagonal it reduces to sum |coeff|^2, and for the
Dwork pencil to the route count.

This module is pure: it never imports the diagram-dependent machinery of
`offdiagonal`.  The allowed-pair data (Phi_allowed, A_allowed) enters through
caller-supplied callbacks, which is what keeps the dependency one-directional,
offdiagonal -> reduction.
"""

from __future__ import annotations

import math
from collections.abc import Callable, Iterable, Sequence
from fractions import Fraction
from itertools import product
from typing import NamedTuple, cast

__all__ = [
    "AmpRule",
    "Coefficient",
    "ExtraTerms",
    "Index",
    "Pencil",
    "PhiRule",
    "asymptotic_spectrum",
    "cefalu_pencil",
    "custom_pencil",
    "dwork_pencil",
    "entry",
    "eval_asymptotic_series",
    "pair_exponent",
    "reduce_section",
]

#: Exponent vector of a monomial or section.
type Index = tuple[int, ...]
#: Coefficient of a pencil monomial: exact rational, float, or complex.
type Coefficient = Fraction | float | complex
#: Allowed-pair exponent Phi_allowed(a, b), or None if the pair is annihilated.
type PhiRule = Callable[[Index, Index], Fraction | float | None]
#: Allowed-pair amplitude A_allowed(a, b).
type AmpRule = Callable[[Index, Index], Coefficient]
#: Extra pencil terms as (monomial, coefficient) pairs.
type ExtraTerms = Iterable[tuple[Index, Coefficient]]


class Pencil(NamedTuple):
    """Reduction data of a pencil: monomials and coefficients of P.

    The defining relation is rearranged as prod z = P(z) / c; one reduction
    step replaces prod z by c^{-1} P(z), branching over these monomials.
    """

    monomials: list[Index]
    coefficients: list[Coefficient]


def dwork_pencil(n: int, extra: ExtraTerms | None = None) -> Pencil:
    """Pencil data of P = sum_i z_i^n + extra, with prod z = P / c.

    Parameters
    ----------
    n : int
        Number of variables (the family degree).
    extra : iterable of (monomial, coefficient), optional
        Extra degree-n terms.  int and str coefficients are read as exact
        rationals, floats via `Fraction.from_float`, and anything else
        (Fraction, complex) is kept as given.

    Returns
    -------
    Pencil
    """
    mons: list[Index] = [tuple(n if j == i else 0 for j in range(n)) for i in range(n)]
    co: list[Coefficient] = [Fraction(1)] * n
    for m, a in extra or []:
        mons.append(tuple(m))
        if isinstance(a, (int, float, str)):
            co.append(Fraction(a))
        else:
            co.append(a)
    return Pencil(mons, co)


def cefalu_pencil(lam: float | Fraction) -> Pencil:
    """Pencil data of P_flat for Cefalù quartics Y_{lambda, psi}.

    Defining equation:
    sum_{i=1}^4 z_i^4 - (lambda/3) (sum_{i=1}^4 z_i^2)^2 + 4 psi z_0 z_1 z_2 z_3 = 0.
    Rearranged for prod z = z_0 z_1 z_2 z_3 = P_flat(z) / (-4 psi):
    P_flat(z) = (1 - lambda/3) sum z_i^4 - (2 lambda / 3) sum_{i < j} z_i^2 z_j^2.
    """
    mons: list[Index] = []
    coeffs: list[Coefficient] = []
    # (1 - lambda/3) sum z_i^4
    c_fermat = (1 - Fraction(lam, 3)) if isinstance(lam, (int, Fraction)) else (1 - lam / 3)
    for i in range(4):
        mons.append(tuple(4 if j == i else 0 for j in range(4)))
        coeffs.append(c_fermat)
    # -2 lambda / 3 sum_{i < j} z_i^2 z_j^2
    c_cross = (-Fraction(2 * lam, 3)) if isinstance(lam, (int, Fraction)) else (-2 * lam / 3)
    for i in range(4):
        for j in range(i + 1, 4):
            mons.append(tuple(2 if k in (i, j) else 0 for k in range(4)))
            coeffs.append(c_cross)
    return Pencil(mons, coeffs)


def custom_pencil(n: int, extra: ExtraTerms | None = None) -> Pencil:
    """Pencil data for sum_i z_i^n + extra; an alias of `dwork_pencil`."""
    return dwork_pencil(n, extra=extra)


def reduce_section(
    gamma: Iterable[int],
    mons: Sequence[Index],
    coeffs: Sequence[Coefficient],
    n: int,
    max_cost: int | None = None,
    maxdepth: int = 24,
) -> dict[Index, dict[int, Coefficient]]:
    """Express z^gamma in the allowed basis: {target: {cost: coefficient}}.

    One step replaces prod z by c^{-1} P, i.e. gamma -> gamma - 1 + m for each
    monomial m of P.  Branches terminate because the minimal entry strictly
    decreases, and a branch that revisits an index is pruned: a cycle only adds
    positive cost without reaching new minima.

    Parameters
    ----------
    gamma : iterable of int
        Exponent vector of the section to reduce.
    mons, coeffs : sequence
        Pencil data: monomials m of P and their coefficients a_m.
    n : int
        Number of variables.
    max_cost : int, optional
        Cost cap.  With the default None a branch stops at the first allowed
        index it reaches, which is what the leading asymptotic term needs.
        With max_cost = c the walk continues through allowed indices up to
        total cost c, collecting the subleading terms of the asymptotic series
        as well; `maxdepth` is then unused because the cap bounds the depth.
    maxdepth : int
        Safety bound on the walk depth in the uncapped mode.

    Returns
    -------
    dict
        {allowed target: {reduction cost: summed coefficient}}.
    """
    g0 = tuple(int(x) for x in gamma)
    out: dict[Index, dict[int, Coefficient]] = {}
    stack: list[tuple[Index, int, Coefficient, int, tuple[Index, ...]]] = [
        (g0, 0, Fraction(1), 0, (g0,))
    ]
    while stack:
        g, cost, coef, depth, path = stack.pop()
        if min(g) == 0:
            out.setdefault(g, {})
            out[g][cost] = out[g].get(cost, Fraction(0)) + coef
            if max_cost is None:
                continue
        if max_cost is None and depth >= maxdepth:
            raise RuntimeError("reduction did not terminate")
        if max_cost is not None and cost >= max_cost:
            continue
        base = tuple(x - 1 for x in g)
        for m, a in zip(mons, coeffs, strict=True):
            nxt = tuple(base[i] + m[i] for i in range(n))
            if nxt in path:
                continue  # a cycle only adds cost without reaching new minima
            stack.append((nxt, cost + 1, coef * a, depth + 1, (*path, nxt)))
    return out


def _undercuts(v: Fraction | float, best: Fraction | float, tol: float) -> bool:
    """v strictly improves on best: exactly for exact data, by tol for floats."""
    return v < best - tol if isinstance(v, float) else v < best


def _ties(v: Fraction | float, best: Fraction | float, tol: float) -> bool:
    """v attains best: exactly for exact data, within tol for floats."""
    return abs(v - best) < tol if isinstance(v, float) else v == best


def pair_exponent(
    gamma: Iterable[int],
    delta: Iterable[int],
    mons: Sequence[Index],
    coeffs: Sequence[Coefficient],
    n: int,
    phi_allowed: PhiRule,
    amp_allowed: AmpRule,
    tol: float = 1e-9,
) -> tuple[Fraction | float | None, Coefficient | None]:
    """(exponent, prefactor) for H[z^gamma conj(z^delta)], or (None, None).

    The shared route-pair engine: both sections are reduced into the allowed
    basis with `reduce_section`, and

        Phi = min over route pairs of
            cost_gamma + cost_delta + phi_allowed(target_gamma, target_delta),

    the prefactor summing coeff * conj(coeff) * amp_allowed over the attaining
    pairs.  Exponents built from exact data (Fraction coefficients and rules)
    are compared exactly; once floating-point data enters -- the solved weights
    f carry solver error -- comparisons use the tolerance `tol` instead.

    Parameters
    ----------
    gamma, delta : iterable of int
        Exponent vectors of the two sections.
    mons, coeffs : sequence
        Pencil data: monomials m of P and their coefficients a_m.
    n : int
        Number of variables.
    phi_allowed, amp_allowed : callable
        Allowed-pair exponent (None if annihilated) and amplitude.
    tol : float
        Comparison tolerance for floating-point exponents.

    Returns
    -------
    tuple
        (exponent, prefactor), or (None, None) if no route survives.
    """
    RA = reduce_section(gamma, mons, coeffs, n)
    RB = reduce_section(delta, mons, coeffs, n)
    best: Fraction | float | None = None
    terms: list[Coefficient] = []
    for (a, ca), (b, cb) in product(RA.items(), RB.items()):
        base = phi_allowed(a, b)
        if base is None:
            continue
        for costa, koa in ca.items():
            for costb, kob in cb.items():
                if koa == 0 or kob == 0:
                    continue
                v = Fraction(costa + costb) + base
                if best is None or _undercuts(v, best, tol):
                    best, terms = v, []
                if _ties(v, best, tol):
                    kob_conj = kob.conjugate() if hasattr(kob, "conjugate") else kob
                    terms.append(koa * kob_conj * amp_allowed(a, b))
    if best is None:
        return None, None
    return best, sum(terms)


def entry(
    gamma: Iterable[int],
    delta: Iterable[int],
    n: int,
    phi_allowed: PhiRule,
    amp_allowed: AmpRule,
    extra: ExtraTerms | None = None,
) -> tuple[Fraction | float | None, Coefficient | None]:
    """(exponent, prefactor) for the Dwork pencil with optional extra terms.

    `phi_allowed(a, b)` is the allowed-pair exponent or None if the pair is
    annihilated, and `amp_allowed(a, b)` its amplitude.
    """
    mons, co = dwork_pencil(n, extra)
    return pair_exponent(gamma, delta, mons, co, n, phi_allowed, amp_allowed)


def asymptotic_spectrum(
    gamma: Iterable[int],
    delta: Iterable[int],
    n: int,
    phi_allowed: PhiRule,
    amp_allowed: AmpRule,
    max_cost: int = 4,
    extra: ExtraTerms | None = None,
) -> list[tuple[Fraction | float, Coefficient]]:
    """Ordered spectrum of (exponent, prefactor) pairs sorted by exponent.

    Unlike `entry`, which keeps only the leading term, the reduction runs with
    a cost cap so that subleading route pairs are collected too.

    Returns
    -------
    list
        [(Phi_0, A_0), (Phi_1, A_1), ...].
    """
    mons, co = dwork_pencil(n, extra)
    RA = reduce_section(gamma, mons, co, n, max_cost=max_cost)
    RB = reduce_section(delta, mons, co, n, max_cost=max_cost)

    spectrum: dict[Fraction | float, Coefficient] = {}
    for (a, ca), (b, cb) in product(RA.items(), RB.items()):
        base = phi_allowed(a, b)
        if base is None:
            continue
        for costa, koa in ca.items():
            for costb, kob in cb.items():
                if koa == 0 or kob == 0:
                    continue
                v = Fraction(costa + costb) + base
                kob_conj = kob.conjugate() if hasattr(kob, "conjugate") else kob
                term = koa * kob_conj * amp_allowed(a, b)
                spectrum[v] = spectrum.get(v, Fraction(0)) + term

    return sorted(spectrum.items(), key=lambda x: x[0])


def eval_asymptotic_series(
    gamma: Iterable[int],
    delta: Iterable[int],
    n: int,
    t: float,
    phi_allowed: PhiRule,
    amp_allowed: AmpRule,
    max_terms: int = 5,
    max_cost: int = 4,
    extra: ExtraTerms | None = None,
) -> float:
    """Evaluate the multi-term asymptotic series H_{gamma, delta}(t) at finite t.

    H_{gamma, delta}(t) = sum_{m=0}^{M-1} A_m e^{-t Phi_m}.
    """
    spec = asymptotic_spectrum(
        gamma, delta, n, phi_allowed, amp_allowed, max_cost=max_cost, extra=extra
    )
    val = 0.0
    for ex, amp in spec[:max_terms]:
        val += float(cast("Fraction | float", amp)) * math.exp(-float(t) * float(ex))
    return val
