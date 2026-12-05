"""Read the family-specific data off an arbitrary pencil's tropicalisation.

The construction splits into two layers, and the split is what makes a general
algorithm possible.

Layer 1 depends only on the large complex structure limit.  The allowed
diagonal exponents solve the equal-volume problem on the essential skeleton B
with its integral affine Lebesgue measure, and the only input is the
tropicalisation: which monomials can balance, hence B, the lattice on it, and
the site set.  Two families with the same tropicalisation have the same allowed
diagonal, whatever their coefficients or the deformation used to reach the
limit.  Nothing about the polarisation enters beyond fixing which line bundle
supplies the sites.

Layer 2 does depend on the family.  The selection rule, the reduction of
forbidden indices and the prefactors are all read off the balance relation on
each facet, which is a statement about the actual defining polynomial.  This
module supplies that reading.

Writing u = -t y and log|c_m| = -t d_m, the tropical maximum
max_m (m.u + log|c_m|) becomes -t min_m (m.y + d_m), so the skeleton is the
locus where

    phi(y) = min_m ( m.y + d_m )

is attained at least twice.  For a pencil sum_i z_i^n - n psi prod z_i the
distinguished monomial carries |c| = |n psi| = e^t, hence d = -1 while the rest
have d = 0 -- note the sign: with d = +1 that term never attains the minimum
and the tie locus comes out wrong.

A stratum where exactly two monomials tie is a facet, and the difference of
that tying pair generates the annihilator of the fibre character there, so it
is the ray r governing the selection rule and the forbidden reduction on that
facet.  Strata where three or more tie are the walls.  For the Dwork pencil
this returns r_j = n e_j - 1 and the expected walls, with nothing about the
family assumed.

Two caveats.  Layer 1's independence of the Euclidean reading needs the facets
to be lattice-equivalent, which holds for the simplex and fails for a general
reflexive polytope; there the integral affine Lebesgue measure must be used
explicitly.  And not every pencil has a skeleton of the expected dimension ---
for z_1^2 z_2 + z_2^2 z_3 + z_3^2 z_1 - 3 psi prod z the two-element strata are
points rather than curves --- so `tropical_strata` should be checked for
dimension before the rest of the pipeline is run on it.
"""

from __future__ import annotations

import itertools
from collections.abc import Iterable, Sequence

import numpy as np

__all__ = ["dwork", "rays", "simplex_grid", "tropical_strata"]


def simplex_grid(n: int, m: int) -> np.ndarray:
    """Barycentric sample of the standard (n-1)-simplex at resolution m."""
    pts = [
        [x / m for x in c] + [1 - sum(c) / m]
        for c in itertools.product(range(m + 1), repeat=n - 1)
        if sum(c) <= m
    ]
    return np.array(pts)


def tropical_strata(
    monomials: Iterable[Sequence[int]],
    offsets: Iterable[float],
    n: int,
    m: int = 300,
    tol: float = 1e-9,
) -> dict[tuple[int, ...], int]:
    """{tying index set: sample count} for the tropical minimum on the simplex.

    Two-element keys are facets of the skeleton, larger ones are walls.
    """
    A = np.asarray(tuple(monomials), dtype=float)
    d = np.asarray(tuple(offsets), dtype=float)
    Y = simplex_grid(n, m)
    V = Y @ A.T + d
    out: dict[tuple[int, ...], int] = {}
    for r in range(len(Y)):
        v = V[r]
        order = np.argsort(v)
        if v[order[1]] - v[order[0]] < tol:
            key = tuple(sorted(int(i) for i in order if v[i] - v[order[0]] < tol))
            out[key] = out.get(key, 0) + 1
    return out


def rays(
    monomials: Iterable[Sequence[int]], offsets: Iterable[float], n: int, m: int = 300
) -> dict[tuple[int, ...], tuple[int, ...]]:
    """{facet tying pair: ray} -- the family-specific input of Layer 2."""
    mons = tuple(monomials)
    A = np.asarray(mons, dtype=np.int64)
    return {
        key: tuple(int(x) for x in A[key[0]] - A[key[1]])
        for key, _ in tropical_strata(mons, offsets, n, m).items()
        if len(key) == 2
    }


def dwork(n: int) -> tuple[list[tuple[int, ...]], list[int]]:
    """(monomials, offsets) for sum_i z_i^n - n psi prod_i z_i."""
    mons = [tuple(n if j == i else 0 for j in range(n)) for i in range(n)]
    mons.append(tuple([1] * n))
    return mons, [0] * n + [-1]
