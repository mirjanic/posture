"""Exact closed forms used as reference targets for the solver.

TORUS (n = 3).  The skeleton B is a circle, there are no affine
singularities, and the equal-volume Laguerre problem is exactly solvable:
the exponents are the rational "floor law"

    f(alpha) = floor((a_i - a_j)^2 / 4) / k,

with a_i, a_j the two nonzero entries of alpha (all patterns reduce to this
by the reduction z_i^3 ~ psi * (z_1 z_2 z_3)).  The floor is a lattice
effect: floor(m^2/4) = max{ab : a + b = m} is a discrete Legendre transform
of the continuum profile m^2/4.

The solver computes the exponents from scratch; `LaguerreProblem.certify`
reproves the equal-volume condition in exact rational arithmetic, and the
test suite checks the solution equals this closed form for k = 2..12.
"""

from __future__ import annotations

from collections.abc import Sequence

import numpy as np
from beartype import beartype

__all__ = ["torus_continuum", "torus_floor_law"]

IndexLike = Sequence[int] | np.ndarray
"""A monomial exponent vector: any integer sequence or int array."""


def _gap(alpha: IndexLike) -> int:
    """|a_i - a_j| over the two largest entries of the monomial."""
    a, b, *_ = sorted((int(x) for x in alpha), reverse=True)
    return a - b


@beartype
def torus_floor_law(alpha: IndexLike, k: int) -> float:
    """Exact torus exponent floor((a_i - a_j)^2 / 4) / k (n = 3)."""
    m = _gap(alpha)
    return (m * m // 4) / k


@beartype
def torus_continuum(alpha: IndexLike, k: int) -> float:
    """Continuum profile (a_i - a_j)^2 / (4k): the floor law without the floor."""
    m = _gap(alpha)
    return m * m / (4.0 * k)
