"""Exact ground truth: theta closed forms, Tate curve, series ring, closed-form systems.

- `theta`: torus exponents from the level-3 theta lattice, in closed form.
- `hesse`: the level-two and level-three balanced matrices on the Hesse pencil
  in closed form, for every psi, with their cusps at the singular members.
- `tate`: mpmath Tate-curve ground truth (the balanced matrix is H = c G^+).
- `series`: exact Puiseux-series pseudo-inverse (a documented, unresolved
  defect at k = 4 remains -- see the module docstring).
- `closed_form`: the exact polynomial system in Q[theta] from frozen cell
  combinatorics, solved by Groebner elimination.
- `eliminate`: the pluggable elimination backends used by `closed_form`.
"""

from __future__ import annotations

from . import closed_form, eliminate, hesse, series, tate, theta
from .closed_form import (
    analyse,
    equal_volume_system,
    solve_system,
    verify_polynomials,
    volume_polynomials,
)
from .eliminate import (
    EliminationBackend,
    SageBackend,
    Solution,
    SympyBackend,
    get_backend,
    system_degree,
)
from .hesse import k2_balanced_matrix, k3_balanced_matrix
from .series import SeriesRing, gram_series, pseudo_entries
from .tate import balanced_matrix, entry_exponents, prefactors
from .theta import floor_law, norm_exponent, theta_exponent

__all__ = [
    "EliminationBackend",
    "SageBackend",
    "SeriesRing",
    "Solution",
    "SympyBackend",
    "analyse",
    "balanced_matrix",
    "closed_form",
    "eliminate",
    "entry_exponents",
    "equal_volume_system",
    "floor_law",
    "get_backend",
    "gram_series",
    "hesse",
    "k2_balanced_matrix",
    "k3_balanced_matrix",
    "norm_exponent",
    "prefactors",
    "pseudo_entries",
    "series",
    "solve_system",
    "system_degree",
    "tate",
    "theta",
    "theta_exponent",
    "verify_polynomials",
    "volume_polynomials",
]
