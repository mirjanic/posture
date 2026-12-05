"""The essential skeleton B and the sites that live on it.

For the Dwork family  sum z_i^n = n psi prod z_i  in P^{n-1}, tropicalising
gives max(n u_1, ..., n u_n, t + sum u_i) with u_i = log|z_i|; the bounded
complex has vertices -t e_i, so

    B = d( t . conv{-e_1,...,-e_n} )  ~  t . dSigma_{n-1},     dim B = n - 2.

n = 3 torus (B = S^1), n = 4 quartic K3 (B = S^2), n = 5 quintic (B = S^3).

Sites are the lattice points of d(k Sigma_{n-1}), enumerated in
`posture.core.monomials`.  Rescaling u = -t y makes t drop out of the whole
problem, which is why the exponents f are t-independent.

AFFINE STRUCTURE.  A `Skeleton` exposes charts; each chart is a d-simplex with
a linear map taking a site alpha to the affine function it induces on that
chart.  `FlatSkeleton` (Stage 1) uses the structure induced from R^n, i.e. the
global linear functional alpha.y restricted to dSigma.  Its discrete affine
curvature therefore sits on the walls of dSigma_{n-1}, not at the isolated
points of the Gross-Siebert discriminant Delta.  For n = 3 (dim B = 1) there is
no curvature invariant and the answers are exact; for n >= 4 replacing this
class is exactly "Stage 2" -- subclass and override `charts`.
"""

from __future__ import annotations

import itertools
import math
from dataclasses import dataclass, field

import numpy as np

from ..types import MatrixF, SitesI, VectorF
from .monomials import allowed_sites, orbit_key

__all__ = ["Chart", "FlatSkeleton"]


@dataclass
class Chart:
    """A d-simplex chart with the site covectors already linearised.

    On this chart a site alpha contributes the affine function
        x  ->  P[alpha] . x + c[alpha],       x in the reference d-simplex.
    `simplex` holds the reference simplex vertices (d+1, d); `weight` is the
    chart's normalised lattice volume.
    """

    P: MatrixF  # (N, d)
    c: VectorF  # (N,)
    simplex: MatrixF  # (d+1, d)
    weight: float
    label: tuple[int, ...]
    # caches filled lazily by `posture.core.cells`: simplex @ P.T, the last
    # interior point of each Qhull cell, and the last enclosed triangulation
    # (`enclosed_triangulation`); not part of the chart's value
    _vertex_covectors: np.ndarray | None = field(
        default=None, init=False, repr=False, compare=False
    )
    _interior: dict[int, np.ndarray] | None = field(
        default=None, init=False, repr=False, compare=False
    )
    _triangulation: tuple | None = field(default=None, init=False, repr=False, compare=False)


class FlatSkeleton:
    """B = dSigma_{n-1} with the flat structure induced from R^n."""

    def __init__(self, n: int, k: int, chi: float = 2.0) -> None:
        self.n, self.k, self.chi = n, k, chi
        self.d = n - 2
        self.sites: SitesI = allowed_sites(n, k)
        self.N = len(self.sites)

        self.keys = sorted({orbit_key(a) for a in self.sites})
        kidx = {ky: i for i, ky in enumerate(self.keys)}
        self.grp = np.array([kidx[orbit_key(a)] for a in self.sites])
        self.M = len(self.keys)
        self.counts = np.bincount(self.grp, minlength=self.M).astype(float)
        self.reps = np.array([int(np.flatnonzero(self.grp == r)[0]) for r in range(self.M)])

        self.charts = [self._chart(v) for v in self.facet_labels()]
        # each chart is a reference d-simplex of Euclidean volume 1/d! carrying
        # weight d!, hence normalised lattice volume 1
        self.volB = float(sum(ch.weight / math.factorial(self.d) for ch in self.charts))
        self.target = self.volB / self.N

    # -- geometry ---------------------------------------------------------
    def facet_labels(self) -> list[tuple[int, ...]]:
        """Facets of dSigma_{n-1}: drop one barycentric coordinate."""
        return list(itertools.combinations(range(self.n), self.n - 1))

    def _chart(self, verts: tuple[int, ...]) -> Chart:
        d = self.d
        c = self.sites[:, verts[0]].astype(float)
        P = self.sites[:, list(verts[1:])].astype(float) - c[:, None]
        simplex = np.vstack([np.zeros(d), np.eye(d)])
        # the standard d-simplex has Euclidean volume 1/d!; weight d! so every
        # facet of dSigma_{n-1} carries normalised lattice volume 1
        return Chart(
            P=self.chi * P,
            c=self.chi * c,
            simplex=simplex,
            weight=float(math.factorial(d)),
            label=verts,
        )

    # -- barycentric helpers ---------------------------------------------
    def chart_to_bary(self, chart: Chart, x: np.ndarray) -> np.ndarray:
        """Chart coordinates -> barycentric coordinates on dSigma_{n-1}."""
        x = np.atleast_2d(x)
        out = np.zeros((len(x), self.n))
        v = chart.label
        out[:, list(v[1:])] = x
        out[:, v[0]] = 1.0 - x.sum(axis=1)
        return out

    def strata(self, dim: int) -> list[tuple[int, ...]]:
        """Index subsets S with |S| = dim+1: the closed strata of dSigma."""
        return list(itertools.combinations(range(self.n), dim + 1))

    def sites_on_stratum(self, S: tuple[int, ...]) -> np.ndarray:
        """Boolean mask of sites supported on the stratum spanned by {e_i, i in S}."""
        comp = [i for i in range(self.n) if i not in S]
        return np.all(self.sites[:, comp] == 0, axis=1) if comp else np.ones(self.N, bool)
