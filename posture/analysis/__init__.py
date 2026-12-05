"""Off-diagonal analysis: selection rule, envelope LP, reduction engine, pencils."""

from __future__ import annotations

from . import offdiagonal, pencils, reduction
from .offdiagonal import (
    argmax_volume,
    cefalu_exponent,
    difference_ray,
    entry_exponent,
    enumerate_pairs,
    envelope_max,
    envelope_max_torus,
    general_exponent,
    non_dwork_exponent,
    offdiagonal_exponent,
    reduction_routes,
    selection_rule,
    torus_entry,
    torus_exponent,
    torus_prefactor,
)
from .pencils import dwork, rays, simplex_grid, tropical_strata
from .reduction import (
    Pencil,
    asymptotic_spectrum,
    cefalu_pencil,
    custom_pencil,
    dwork_pencil,
    entry,
    eval_asymptotic_series,
    pair_exponent,
    reduce_section,
)

__all__ = [
    "Pencil",
    "argmax_volume",
    "asymptotic_spectrum",
    "cefalu_exponent",
    "cefalu_pencil",
    "custom_pencil",
    "difference_ray",
    "dwork",
    "dwork_pencil",
    "entry",
    "entry_exponent",
    "enumerate_pairs",
    "envelope_max",
    "envelope_max_torus",
    "eval_asymptotic_series",
    "general_exponent",
    "non_dwork_exponent",
    "offdiagonal",
    "offdiagonal_exponent",
    "pair_exponent",
    "pencils",
    "rays",
    "reduce_section",
    "reduction",
    "reduction_routes",
    "selection_rule",
    "simplex_grid",
    "torus_entry",
    "torus_exponent",
    "torus_prefactor",
    "tropical_strata",
]
