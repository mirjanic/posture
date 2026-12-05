"""Lattice sites on the scaled simplex boundary and their S_n orbits.

The sites of the level-k problem are the lattice points of d(k Sigma_{n-1}),
i.e. the *allowed* monomials of the base paper: alpha in Z^n_{>=0} with
sum alpha = k and min alpha = 0.  Count C(k+n-1,n-1) - C(k-1,n-1).

The enumeration order produced here is part of the numeric contract: table
rows, solver vectors and the certification all index sites in this order, so
it must not change.
"""

from __future__ import annotations

from collections.abc import Iterator

import numpy as np
from beartype import beartype
from jaxtyping import jaxtyped

from ..types import SitesI

__all__ = ["allowed_sites", "compositions", "orbit_key", "orbit_keys"]


def compositions(k: int, n: int) -> Iterator[tuple[int, ...]]:
    """Yield every composition of `k` into `n` nonnegative parts."""
    if n == 1:
        yield (k,)
        return
    for first in range(k + 1):
        for rest in compositions(k - first, n - 1):
            yield (first, *rest)


@jaxtyped(typechecker=beartype)
def allowed_sites(n: int, k: int) -> SitesI:
    """Sorted lattice points of d(k Sigma_{n-1}): sum alpha = k, min alpha = 0."""
    return np.array(sorted(a for a in compositions(k, n) if min(a) == 0), dtype=np.int64)


@jaxtyped(typechecker=beartype)
def orbit_key(alpha: np.ndarray | tuple[int, ...]) -> tuple[int, ...]:
    """S_n-invariant label: sites in one orbit share f by symmetry."""
    return tuple(sorted((int(a) for a in alpha), reverse=True))


@jaxtyped(typechecker=beartype)
def orbit_keys(n: int, k: int) -> SitesI:
    """The S_n orbit keys of level k as an (M, n) array, in the order of the solvers.

    Row r is the r-th entry of sorted({orbit_key(a) for a in allowed_sites(n, k)}):
    the nonincreasing kappa_0 >= ... >= kappa_{n-1} = 0 with sum k (partitions of k
    into at most n - 1 parts), sorted lexicographically.  Built without enumerating
    the C(k+n-1, n-1) sites, so it serves levels where those would not fit in memory.
    """
    # ascending q_1 <= ... <= q_{n-1} with sum k: q_j ranges over [q_{j-1}, rest / (n-j)]
    parts: list[np.ndarray] = []
    rest = np.full(1, k, dtype=np.int64)
    lo = np.zeros(1, dtype=np.int64)
    for j in range(1, n - 1):
        cnt = np.maximum(rest // (n - j) - lo + 1, 0)
        idx = np.repeat(np.arange(len(lo)), cnt)
        q = lo[idx] + np.arange(int(cnt.sum())) - np.repeat(np.cumsum(cnt) - cnt, cnt)
        parts = [p[idx] for p in parts] + [q]
        rest, lo = rest[idx] - q, q
    q = np.column_stack([*parts, rest]) if parts else rest[:, None]
    kappa = np.column_stack([q[:, ::-1], np.zeros(len(q), dtype=np.int64)])
    return kappa[np.lexsort(kappa[:, ::-1].T)]
