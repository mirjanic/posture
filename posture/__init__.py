"""posture: balanced metrics at the large complex structure limit.

Computes the power-law exponents f(alpha) of the balanced-metric coefficients of
the Calabi-Yau hypersurfaces prod_i z_i = tau P(z) in P^{n-1} as tau -> 0, for
admissible P (cubic curves n=3, quartic K3 surfaces n=4, quintic threefolds
n=5, ...).  The exponents do not depend on P: they solve a semi-discrete optimal
transport problem on the essential skeleton.  No Donaldson iteration, no Monte Carlo.

`analysis` covers the entries beyond the allowed diagonal (selection rule,
envelope LP, pencil reduction engine); `exact` holds the exact ground truth
(theta closed forms, Tate curve, series ring, closed-form polynomial systems).
"""

from __future__ import annotations

from . import analysis, core, exact, reference, solver
from .analysis import (
    asymptotic_spectrum,
    cefalu_exponent,
    cefalu_pencil,
    eval_asymptotic_series,
    non_dwork_exponent,
)
from .core import polytope
from .core.monomials import allowed_sites, orbit_key
from .core.skeleton import Chart, FlatSkeleton
from .solver.laguerre import LaguerreProblem
from .solver.split import SplitProblem, solve_split

__all__ = [
    "Chart",
    "FlatSkeleton",
    "LaguerreProblem",
    "SplitProblem",
    "allowed_sites",
    "analysis",
    "asymptotic_spectrum",
    "cefalu_exponent",
    "cefalu_pencil",
    "core",
    "eval_asymptotic_series",
    "exact",
    "non_dwork_exponent",
    "orbit_key",
    "polytope",
    "reference",
    "solve_split",
    "solver",
]
