"""Laguerre cell geometry on a chart: one implementation, several backends.

On a chart a site i owns the cell

    Lag_i = { x in the chart simplex : P_i.x + c_i + f_i <= P_j.x + c_j + f_j
              for all sites j },

a convex H-polytope in the reference d-simplex.  Each backend returns

    (volume, integral of the winning affine piece over the cell, W)

where the volume and integral are in the chart's normalised lattice measure
and W (None unless requested) maps a site index j to the interface measure
between the cells of i and j -- the off-diagonal entry of the
optimal-transport Hessian, d vol_i / d f_j.  Summed over charts, W is the
derivative of the total cell volume (tests/test_cells_hessian.py pins this
against finite differences).  That includes a fold interface: two sites
swapped by a coordinate transposition tie along the whole ridge between
their facets, the partner's constraint reproduces a wall of the chart, and
the wall edge is booked to the partner with its full measure -- never to
the wall, and never split with it.

Four execution paths share this interface:

- `cell_1d`      exact interval clipping, d = 1
- `cell_2d`      Sutherland-Hodgman clipping with edge provenance, d = 2
- `cell_qhull`   HalfspaceIntersection + Chebyshev-centre LP, d >= 3
- `cell_general` divergence recursion via `posture.core.polytope`, any d

`laguerre_cell` dispatches: backend="auto" uses the specialised routine for
the dimension (falling back to the divergence recursion if Qhull fails) and
backend="general" forces the recursion everywhere, which is the cross-check
used in the test suite.

Candidate pruning: only sites that beat i at some simplex vertex can cut the
cell; when many remain, the by-distance ordering from a KDTree (cached in
`RankCache`) processes near sites first so far ones can be skipped.  When many
cells of one chart are wanted at once, `regular_triangulation` gives every
site its exact constraint set -- its neighbours in the triangulation dual to
the diagram -- and `power_cells` passes them as `candidates`, so no cell scans
all N sites (`power_cells_2d` additionally reads interior cells off the
triangulation in one vectorised pass).

The constraint assembly itself -- the site-vs-site rows A, b, the simplex
walls, and the first candidate pass -- lives in `cell_rows`, `simplex_walls`
and `candidate_sites`, shared with the symbolic polynomial path of
`posture.exact.closed_form` so the combinatorics is defined in exactly one
place.
"""

from __future__ import annotations

import contextlib
import itertools
import logging
import math
import os
from typing import TYPE_CHECKING

import numpy as np
from beartype import beartype
from jaxtyping import jaxtyped

from ..types import MatrixF, VectorF, WeightsF
from .polytope import reduce_constraints, volume_and_facets
from .skeleton import Chart

if TYPE_CHECKING:
    from collections.abc import Iterable

    from scipy.spatial import KDTree

__all__ = [
    "RankCache",
    "candidate_sites",
    "cell_1d",
    "cell_2d",
    "cell_general",
    "cell_qhull",
    "cell_rows",
    "clip_halfplane",
    "clipped_cells",
    "enclosed_triangulation",
    "laguerre_cell",
    "lower_envelope_1d",
    "power_cells",
    "power_cells_2d",
    "process_facets",
    "regular_triangulation",
    "simplex_walls",
]

logger = logging.getLogger(__name__)

#: (volume, envelope integral, interface measures by site or None)
CellResult = tuple[float, float, "dict[int, float] | None"]


# ---------------------------------------------------------------------------
# constraint assembly (shared by the numeric backends and the symbolic path)
# ---------------------------------------------------------------------------


def cell_rows(chart: Chart, f: WeightsF, i: int | np.integer) -> tuple[MatrixF, VectorF]:
    """Site-vs-site constraints of the cell of site `i` on `chart`.

    Returns `(A, b)` with one row per site j: the cell is
    `{x : A[j].x + b[j] >= 0 for all j}`, where row j is the competing
    covector difference `P_j - P_i` with offset `(c_j + f_j) - (c_i + f_i)`.
    Row `i` itself is identically zero.  The A matrix depends only on the
    chart; the offsets alone move with the weights f -- which is what makes
    cell vertices affine in theta, the basis of `posture.exact.closed_form`.
    """
    A = chart.P - chart.P[i]
    b = (chart.c + f) - (chart.c[i] + f[i])
    return A, b


def simplex_walls(d: int) -> tuple[MatrixF, VectorF]:
    """Constraint rows of the reference d-simplex: x_l >= 0, 1 - sum x >= 0."""
    A = np.vstack([np.eye(d), -np.ones((1, d))])
    b = np.concatenate([np.zeros(d), np.ones(1)])
    return A, b


def candidate_sites(
    simplex: MatrixF,
    A: MatrixF,
    b: VectorF,
    i: int | np.integer,
    tol: float = 1e-12,
) -> tuple[np.ndarray, MatrixF]:
    """Sites whose constraint can cut the cell: those beating i at a vertex.

    Evaluates the slacks `s = simplex @ A.T + b` at the simplex vertices and
    returns `(cand, s)`: the indices (i excluded) that are negative somewhere,
    and the full vertex-slack matrix for callers that order candidates by it.
    A site attaining its minimum slack >= 0 never beats i on the simplex and
    cannot border the cell.
    """
    s_at_v = simplex @ A.T + b
    cand = np.flatnonzero(s_at_v.min(axis=0) < tol)
    return cand[cand != i], s_at_v


# ---------------------------------------------------------------------------
# candidate pruning
# ---------------------------------------------------------------------------


class RankCache:
    """Per-chart KDTree distance ranks, owned by the caller.

    For each chart the cache stores the KDTree of the site covectors P and,
    for every requested site i, the rank of every site in the by-distance
    ordering seen from i.  Keys are chart labels (unique within a skeleton),
    never object ids.  Solving only ever needs the orbit representatives, so
    that is all the solver prebuilds; evaluating a cell at an arbitrary site
    -- which the transport diagnostics do -- needs its row too.
    """

    def __init__(self) -> None:
        self._entries: dict[tuple[int, ...], tuple[KDTree, dict[int, np.ndarray]]] = {}

    def ensure(self, charts: Iterable[Chart], indices: Iterable[int]) -> None:
        """Build the by-distance site ordering seen from each site in `indices`."""
        from scipy.spatial import KDTree

        for chart in charts:
            entry = self._entries.get(chart.label)
            if entry is None:
                entry = (KDTree(chart.P), {})
                self._entries[chart.label] = entry
            tree, ranks = entry
            for i in indices:
                i = int(i)
                if i in ranks:
                    continue
                _, knn = tree.query(chart.P[i], k=len(chart.P))
                r = np.empty(len(chart.P), dtype=int)
                r[knn] = np.arange(len(chart.P))
                ranks[i] = r

    def for_chart(self, chart: Chart) -> dict[int, np.ndarray]:
        """The {site: rank array} mapping cached for `chart`."""
        return self._entries[chart.label][1]


def _order_candidates(
    s_at_v: np.ndarray,
    cand: np.ndarray,
    i: int | np.integer,
    chart: Chart,
    ranks: RankCache | None,
) -> np.ndarray:
    """Order candidate cuts by distance rank (or by vertex slack without a cache)."""
    if ranks is not None:
        r = ranks.for_chart(chart)[int(i)]
        return cand[np.argsort(r[cand])]
    return cand[np.argsort(s_at_v[:, cand].min(axis=0))]


# ---------------------------------------------------------------------------
# 2d clipping with edge provenance
# ---------------------------------------------------------------------------


def clip_halfplane(
    poly: np.ndarray,
    edges: list[int],
    a: np.ndarray,
    b: float,
    tag: int,
) -> tuple[np.ndarray, list[int], bool]:
    """Sutherland-Hodgman clipping: keep {x : a.x + b >= 0}.

    Tracking which cut made each edge makes the interface lengths (the OT
    Hessian) come out for free.

    `edges[i]` labels the edge leaving vertex i.  A vertex lying exactly on
    the cut line whose successor is cut away starts the new edge along the
    line, so it takes the new `tag`: keeping its old label would book the new
    interface to the site whose edge was just removed.  Such exact ties are
    the rule, not the exception, at symmetric weights -- the constraints of a
    fold pair meet exactly on the ridge.
    """
    s = poly @ a + b
    if s.min() >= -1e-13:
        return poly, edges, False
    if s.max() <= 1e-13:
        return poly[:0], [], True
    out, oute = [], []
    m = len(poly)
    for i in range(m):
        j = (i + 1) % m
        si, sj = s[i], s[j]
        if si >= 0:
            out.append(poly[i])
            oute.append(tag if (si == 0 and sj < 0) else edges[i])
        if (si < 0 < sj) or (sj < 0 < si):
            out.append(poly[i] + (si / (si - sj)) * (poly[j] - poly[i]))
            oute.append(tag if si >= 0 else edges[i])
    if not out:
        return poly[:0], [], True
    return np.array(out), oute, False


def _polygon_centroid(poly: np.ndarray) -> np.ndarray:
    """Centroid of a 2d polygon by the shoelace formula (mean if degenerate)."""
    x, y = poly[:, 0], poly[:, 1]
    xn, yn = np.roll(x, -1), np.roll(y, -1)
    cr = x * yn - xn * y
    a = cr.sum()
    if abs(a) < 1e-300:
        return poly.mean(axis=0)
    return np.array([((x + xn) * cr).sum(), ((y + yn) * cr).sum()]) / (3 * a)


def _polytope_centroid(V, A, b, d, vol) -> np.ndarray:
    """Centroid of a convex polytope from its vertices, via fan triangulation.

    Uses the vertex set only; for the small cells that occur here a Qhull-free
    fan from V[0] over the facet simplices is enough, and falls back to the
    vertex mean if the fan degenerates.
    """
    if len(V) <= d + 1:
        return V.mean(axis=0)
    try:
        from scipy.spatial import ConvexHull

        h = ConvexHull(V)
        c = np.zeros(d)
        tot = 0.0
        p0 = V[h.vertices[0]]
        for simp in h.simplices:
            pts = V[simp]
            Mx = pts - p0
            w = abs(np.linalg.det(Mx)) / math.factorial(d)
            if w == 0:
                continue
            c += w * (pts.sum(axis=0) + p0) / (d + 1)
            tot += w
        if tot > 0:
            return c / tot
    except Exception:
        pass
    return V.mean(axis=0)


# ---------------------------------------------------------------------------
# specialised dim 1
# ---------------------------------------------------------------------------


def cell_1d(chart: Chart, f: WeightsF, i: int | np.integer, want_hess: bool) -> CellResult:
    """Cell of site i on a d = 1 chart by direct interval clipping."""
    N = chart.P.shape[0]
    A, b = cell_rows(chart, f, i)
    a = A[:, 0]
    lo, hi, jlo, jhi = 0.0, 1.0, -1, -1
    for j in range(N):
        if j == i:
            continue
        aj, bj = a[j], b[j]
        if aj > 0:
            x = -bj / aj
            if x > lo:
                lo, jlo = x, j
        elif aj < 0:
            x = -bj / aj
            if x < hi:
                hi, jhi = x, j
        elif bj < 0:
            return 0.0, 0.0, None
        if lo >= hi:
            return 0.0, 0.0, None
    L = (hi - lo) * chart.weight
    integ = L * (chart.P[i, 0] * 0.5 * (lo + hi) + chart.c[i] + f[i])
    hess = None
    if want_hess:
        hess = {}
        for j in (jlo, jhi):
            if j >= 0:
                hess[j] = hess.get(j, 0.0) + chart.weight / abs(a[j])
    return L, integ, hess


# ---------------------------------------------------------------------------
# specialised dim 2
# ---------------------------------------------------------------------------


def cell_2d(
    chart: Chart,
    f: WeightsF,
    i: int | np.integer,
    want_hess: bool,
    ranks: RankCache | None = None,
    *,
    candidates: np.ndarray | None = None,
    fold_walls: bool = True,
) -> CellResult:
    """Cell of site i on a d = 2 chart by Sutherland-Hodgman clipping.

    By default every site is screened as a possible cut.  `candidates`, when
    given, replaces that screen: only those sites can bound the cell.  The
    neighbours of i in the regular triangulation of the lifted points
    (P_j, c_j + f_j) are such a set, since they bound the unrestricted power
    cell, so a caller holding that triangulation pays O(degree) per cell
    instead of O(N).  `fold_walls` books an edge lying on a chart wall to the
    fold partner across the ridge, which is right on the closed skeleton B; a
    problem posed on a single facet, whose walls are a true boundary, passes
    False.
    """
    V = chart.simplex
    if candidates is None:
        A, b = cell_rows(chart, f, i)
        ids = None
        rem, s_at_v = candidate_sites(V, A, b, i)
        if len(rem):
            rem = _order_candidates(s_at_v, rem, i, chart, ranks)
    else:
        # rows for the candidates only, indexed locally; `ids` maps back
        ids = np.asarray(candidates, dtype=np.int64)
        ids = ids[ids != i]
        A = chart.P[ids] - chart.P[i]
        b = (chart.c[ids] + f[ids]) - (chart.c[i] + f[i])
        s_at_v = V @ A.T + b
        rem = np.flatnonzero(s_at_v.min(axis=0) < 1e-12)
        rem = rem[np.argsort(s_at_v[:, rem].min(axis=0))]
    poly, edges, pos = V, [-1, -1, -1], 0
    while pos < len(rem):
        for _ in range(6):
            if pos >= len(rem):
                break
            j = rem[pos]
            pos += 1
            poly, edges, empty = clip_halfplane(poly, edges, A[j], b[j], j)
            if empty:
                return 0.0, 0.0, None
        if pos < len(rem):
            tail = rem[pos:]
            keep = (poly @ A[tail].T + b[tail]).min(axis=0) < 1e-12
            rem = np.concatenate([rem[:pos], tail[keep]])
    if len(poly) < 3:
        return 0.0, 0.0, None
    x, y = poly[:, 0], poly[:, 1]
    area = 0.5 * abs(np.dot(x, np.roll(y, -1)) - np.dot(y, np.roll(x, -1)))
    vol = area * chart.weight
    cen = _polygon_centroid(poly)
    integ = vol * (chart.P[i] @ cen + chart.c[i] + f[i])
    hess = None
    if want_hess:
        hess = {}
        m = len(poly)
        for e in range(m):
            j = edges[e]
            p, q = poly[e], poly[(e + 1) % m]
            L = float(np.linalg.norm(q - p))
            if j >= 0:
                w = chart.weight * L / float(np.linalg.norm(A[j]))
                key = int(j) if ids is None else int(ids[j])
                hess[key] = hess.get(key, 0.0) + w
            elif fold_walls and L > 0 and len(rem):
                # An edge on a chart wall is a fold interface when some site's
                # constraint vanishes along it: the fold partner across the
                # ridge.  It is booked to that site with its full measure.
                tied = _wall_partners(A, b, rem, p, q)
                for t in tied:
                    key = int(t) if ids is None else int(ids[t])
                    hess[key] = hess.get(key, 0.0) + chart.weight * L / (
                        len(tied) * float(np.linalg.norm(A[t]))
                    )
    return vol, integ, hess


def _wall_partners(
    A: np.ndarray, b: np.ndarray, cand: np.ndarray, p: np.ndarray, q: np.ndarray
) -> np.ndarray:
    """Candidate sites whose constraint vanishes at both ends of a wall edge.

    Such a site ties with the cell's own site along the whole edge, which lies
    on a ridge of the skeleton: the two are a fold pair, and the edge is their
    interface.  Raising the partner's weight moves the interface onto the far
    facet, where this chart does not see it, and lowering it moves it onto
    this one; the derivative of the total mass is the full interface measure,
    so the edge is booked here, to the partner, and never to the wall.

    At the equal-volume weights a wall edge has at most one partner, the
    transposition image of the cell's own site: the owners at a generic ridge
    point are exactly such a pair (the walls lemma of the manuscript).  The
    caller's even split between several partners only matters at other weights.
    """
    tol = 1e-10 * max(1.0, float(np.abs(b[cand]).max()))
    sp_ = A[cand] @ p + b[cand]
    sq_ = A[cand] @ q + b[cand]
    return cand[(np.abs(sp_) <= tol) & (np.abs(sq_) <= tol)]


def regular_triangulation(chart: Chart, f: WeightsF, tol: float = 1e-12):
    """The regular triangulation dual to the diagram of x -> P_j.x + c_j + f_j.

    The vertices of the minimisation diagram are dual to the lower facets of
    the convex hull of the lifted points (P_j, c_j + f_j): a facet whose
    outward normal has n_z < 0 is the point y where its d+1 affine functions
    tie, P_a.y + b_a = P_c.y + b_c.  Two sites share a wall of the full,
    unclipped diagram exactly when they share an edge of a lower facet, so the
    neighbours of i are the only sites whose constraint can cut its cell; a
    site that is not a lower-hull vertex has an empty cell.

    Returns (tri, Y, good, nb, edges, mult): the lower facets (T, d+1); their
    dual vertices (T, d), NaN where `good` is False (a facet flat in P, of
    affinely dependent sites, has none); the (N, N) csr adjacency; and the
    unique edges with the number of lower facets containing each (1 exactly
    on the boundary of the triangulation).
    """
    import scipy.sparse as sp
    from scipy.spatial import ConvexHull

    P = chart.P
    b = chart.c + f
    N, d = P.shape
    hull = ConvexHull(np.column_stack([P, b]), qhull_options="Qt Qbb Qc")
    # 'Qbb' rescales the lifted coordinate, so of the facet equations only the
    # sign of n_z is used; the dual vertex solves its d x d tie system directly
    tri = hull.simplices[hull.equations[:, d] < -tol]
    M = P[tri[:, 1:]] - P[tri[:, :1]]  # (T, d, d), row r = P_{r+1} - P_0
    rhs = b[tri[:, :1]] - b[tri[:, 1:]]  # (T, d)
    # the explicit 2x2 determinant keeps d = 2 bit-identical to the old routine
    det = M[:, 0, 0] * M[:, 1, 1] - M[:, 0, 1] * M[:, 1, 0] if d == 2 else np.linalg.det(M)
    scale = max(1.0, float(np.abs(P).max())) ** d
    good = np.abs(det) > 1e-12 * scale
    Y = np.full((len(tri), d), np.nan)
    Y[good] = np.linalg.solve(M[good], rhs[good][..., None])[..., 0]

    pairs = [(a, c) for a in range(d + 1) for c in range(a + 1, d + 1)]
    e = np.sort(np.concatenate([tri[:, [a, c]] for a, c in pairs]), axis=1)
    # unique rows via the key a*N + b, which sorts exactly as the pair (a, b)
    keys, mult = np.unique(e[:, 0].astype(np.int64) * N + e[:, 1], return_counts=True)
    edges = np.column_stack([keys // N, keys % N])
    nb = sp.coo_matrix(
        (
            np.ones(2 * len(edges)),
            (np.r_[edges[:, 0], edges[:, 1]], np.r_[edges[:, 1], edges[:, 0]]),
        ),
        shape=(N, N),
    ).tocsr()
    return tri, Y, good, nb, edges, mult


def power_cells(
    chart: Chart,
    f: WeightsF,
    sites: np.ndarray | None = None,
    want_hess: bool = True,
    tol: float = 1e-12,
    *,
    facet_backend: str = "numpy",
):
    """Many cells of one chart, from a single regular triangulation.

    In d = 2 this is `power_cells_2d`.  In d >= 3 each requested site goes
    through `cell_qhull` (with the recursion as fallback, as in
    `laguerre_cell`) with its triangulation neighbours as `candidates`
    -- exact, since only they can cut the cell -- so no cell scans all N
    sites, and with the mean of its dual vertices offered as a first interior
    point, which on a fresh chart saves most Chebyshev LPs.  No wall edges are
    booked (`fold_walls=False`): this serves problems posed on one facet.

    Returns (vol, integ, W) for `sites` (default: all) in the conventions of
    `power_cells_2d`.
    """
    import scipy.sparse as sp

    d = chart.simplex.shape[1]
    if d == 2:
        return power_cells_2d(chart, f, sites=sites, want_hess=want_hess, tol=tol)
    N = len(chart.P)
    sites = np.arange(N) if sites is None else np.asarray(sites, dtype=np.int64)
    tri, Y, good, nb, _, _ = regular_triangulation(chart, f, tol)
    T = len(tri)
    inc = sp.csr_matrix(
        (np.ones(tri.size), (tri.ravel(), np.repeat(np.arange(T), d + 1))), shape=(N, T)
    )
    vol = np.zeros(len(sites))
    integ = np.zeros(len(sites))
    rows: list[np.ndarray] = []
    cols: list[np.ndarray] = []
    vals: list[np.ndarray] = []
    for r, i in enumerate(sites):
        lo, hi = nb.indptr[i], nb.indptr[i + 1]
        if lo == hi:
            continue  # not a lower-hull vertex: empty cell
        fac = inc.indices[inc.indptr[i] : inc.indptr[i + 1]]
        fac = fac[good[fac]]
        x0 = Y[fac].mean(axis=0) if len(fac) else None
        v, ig, hs = _qhull_cell(chart, f, i, want_hess, None, facet_backend, nb.indices[lo:hi], x0)
        vol[r], integ[r] = v, ig
        if want_hess and hs:
            rows.append(np.full(len(hs), r))
            cols.append(np.fromiter(hs.keys(), dtype=np.int64, count=len(hs)))
            vals.append(np.fromiter(hs.values(), dtype=float, count=len(hs)))
    W = None
    if want_hess:
        if rows:
            W = sp.coo_matrix(
                (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                shape=(len(sites), N),
            ).tocsr()
        else:
            W = sp.csr_matrix((len(sites), N))
    return vol, integ, W


def power_cells_2d(
    chart: Chart,
    f: WeightsF,
    sites: np.ndarray | None = None,
    want_hess: bool = True,
    tol: float = 1e-12,
):
    """Many cells of a d = 2 chart at once, read off the regular triangulation.

    The vertices of the minimisation diagram of x -> P_j.x + c_j + f_j are dual
    to the lower facets of the convex hull of the lifted points
    (P_j, c_j + f_j): the facet with outward normal (n_P, n_z), n_z < 0, is the
    point y = n_P / n_z where its three affine functions tie.  A site that is
    an interior vertex of the triangulation, all of whose dual vertices lie
    inside the chart simplex, owns exactly the polygon of those dual vertices
    taken around its fan; its area, first moment and interface lengths (the
    segments joining the dual vertices of the two facets on each edge) are
    computed for all such sites in one vectorised pass.  Every other requested
    site -- on the hull, or with a cell reaching the simplex boundary -- goes
    through `cell_2d` with its triangulation neighbours as `candidates`, so
    the geometry of clipped cells is the single routine's.  A site that is not
    a lower-hull vertex has an empty cell.  No wall edges are booked
    (`fold_walls=False`): this serves problems posed on one facet.

    Returns (vol, integ, W) for `sites` (default: all), in the conventions of
    `cell_2d`; W is a (len(sites), N) csr matrix of interface measures, or
    None without `want_hess`.
    """
    import scipy.sparse as sp

    P = chart.P
    b = chart.c + f
    N = len(P)
    sites = np.arange(N) if sites is None else np.asarray(sites, dtype=np.int64)
    pos = np.full(N, -1)
    pos[sites] = np.arange(len(sites))
    vol = np.zeros(len(sites))
    integ = np.zeros(len(sites))
    rows: list[np.ndarray] = []
    cols: list[np.ndarray] = []
    vals: list[np.ndarray] = []

    tri, Y, good, nb, ue, emult = regular_triangulation(chart, f, tol)
    T = len(tri)
    on_hull = np.zeros(N, bool)  # edges of multiplicity 1 bound the triangulation
    on_hull[ue[emult == 1].ravel()] = True

    # fans: incidences (site, facet) sorted by site, then by angle around P_site
    inc_s = tri.ravel()
    inc_t = np.repeat(np.arange(T), 3)
    cen = P[tri].mean(axis=1)
    ang = np.arctan2(cen[inc_t, 1] - P[inc_s, 1], cen[inc_t, 0] - P[inc_s, 0])
    order = np.lexsort((ang, inc_s))
    s_sorted, t_sorted = inc_s[order], inc_t[order]
    starts = np.flatnonzero(np.r_[True, s_sorted[1:] != s_sorted[:-1]])
    ends = np.r_[starts[1:], len(order)]
    nxt = np.arange(len(order)) + 1
    nxt[ends - 1] = starts
    group_site = s_sorted[starts]

    with np.errstate(invalid="ignore"):
        inside = good & (Y[:, 0] > tol) & (Y[:, 1] > tol) & (Y[:, 0] + Y[:, 1] < 1.0 - tol)
    bad = np.zeros(N, bool)
    np.logical_or.at(bad, s_sorted, ~inside[t_sorted])
    interior = ~bad & ~on_hull  # a closed fan, every dual vertex in the simplex

    want = pos[group_site] >= 0
    gsel = want & interior[group_site]
    if gsel.any():
        Ya, Yb = Y[t_sorted], Y[t_sorted[nxt]]
        cr = Ya[:, 0] * Yb[:, 1] - Ya[:, 1] * Yb[:, 0]
        a2 = np.add.reduceat(cr, starts)
        mx = np.add.reduceat((Ya[:, 0] + Yb[:, 0]) * cr, starts) / 6.0
        my = np.add.reduceat((Ya[:, 1] + Yb[:, 1]) * cr, starts) / 6.0
        sgn = np.sign(a2)
        area = 0.5 * np.abs(a2)
        s_int = group_site[gsel]
        w = chart.weight
        vol[pos[s_int]] = area[gsel] * w
        m1 = np.column_stack([mx, my])[gsel] * sgn[gsel, None]
        integ[pos[s_int]] = w * (np.einsum("ij,ij->i", P[s_int], m1) + b[s_int] * area[gsel])
        if want_hess:
            # the edge shared by consecutive facets t, t' of the fan of s is (s, j)
            ta, tb = tri[t_sorted], tri[t_sorted[nxt]]
            shared = (ta[:, :, None] == tb[:, None, :]).any(axis=2) & (ta != s_sorted[:, None])
            j = ta[np.arange(len(ta)), np.argmax(shared, axis=1)]
            L = np.linalg.norm(Yb - Ya, axis=1)
            keep = interior[s_sorted] & (pos[s_sorted] >= 0) & (L > 0)
            si, sj, Lk = s_sorted[keep], j[keep], L[keep]
            rows.append(pos[si])
            cols.append(sj)
            vals.append(w * Lk / np.linalg.norm(P[si] - P[sj], axis=1))

    # everything else through the single clipping routine
    rest = sites[~interior[sites]]
    for i in rest:
        lo, hi = nb.indptr[i], nb.indptr[i + 1]
        if lo == hi:
            continue  # not a lower-hull vertex: empty cell
        v, ig, hs = cell_2d(chart, f, i, want_hess, candidates=nb.indices[lo:hi], fold_walls=False)
        vol[pos[i]], integ[pos[i]] = v, ig
        if want_hess and hs:
            ks = np.fromiter(hs.keys(), dtype=np.int64, count=len(hs))
            rows.append(np.full(len(hs), pos[i]))
            cols.append(ks)
            vals.append(np.fromiter(hs.values(), dtype=float, count=len(hs)))

    W = None
    if want_hess:
        if rows:
            W = sp.coo_matrix(
                (np.concatenate(vals), (np.concatenate(rows), np.concatenate(cols))),
                shape=(len(sites), N),
            ).tocsr()
        else:
            W = sp.csr_matrix((len(sites), N))
    return vol, integ, W


# ---------------------------------------------------------------------------
# every cell of a chart clipped to its simplex, in one vectorised pass
# ---------------------------------------------------------------------------


def _enclosing_sites(P: np.ndarray, b: np.ndarray, V: np.ndarray):
    """d+1 auxiliary sites around the point set, lifted so that they own no point of V.

    Their covectors are the vertices of the simplex {x_l >= -rho, sum x <= rho sqrt(d)}
    about the centre of the bounding box of P, which contains the ball of radius rho,
    twice the box's circumradius.  The lift makes each one cost more, everywhere on
    the chart simplex, than the largest of the real affine functions -- which by
    convexity is at most its value at a simplex vertex -- so the diagram on the
    simplex is unchanged.
    """
    _, d = P.shape
    lo, hi = P.min(axis=0), P.max(axis=0)
    span = max(float((hi - lo).max()), 1.0)
    rho = 2.0 * span * math.sqrt(d)
    D = np.tile(-rho * np.ones(d), (d + 1, 1))
    D[1:] += (rho * math.sqrt(d) + d * rho) * np.eye(d)
    D += 0.5 * (lo + hi)
    gmax = float((V @ P.T + b).max())
    bD = gmax - (V @ D.T).min(axis=0) + span
    return D, bD


def enclosed_triangulation(chart: Chart, f: WeightsF, tol: float = 1e-12, *, reuse: bool = True):
    """The regular triangulation of the lifted sites, closed off by enclosing sites.

    As `regular_triangulation`, but with d+1 auxiliary sites appended (indices N..N+d,
    see `_enclosing_sites`).  They own no point of the chart simplex, so the diagram
    there is unchanged, but every real site is now interior to the triangulation: no
    real cell is unbounded, and the lifted point set has no vertical facets.  The
    latter matters for speed -- the sites of a chart fill a lattice polytope whose
    boundary faces carry many coplanar points, and Qhull's merging of those vertical
    facets cost it ten times the triangulation itself (n = 5, k = 160 chamber: 10 s
    against 1.2 s).

    With `reuse` the last triangulation of this chart (cached on it) is tried first:
    a triangulation of all the points whose lifted surface is locally convex across
    every interior face -- the vertex of each neighbouring facet lies above the
    facet's hyperplane, P_q.Y_t + b_q >= h_t -- is the regular one, so between
    nearby weights (successive Newton steps) Qhull is skipped whenever no flip is
    needed.

    Returns (simp, Y, good, nbr): the lower facets (T, d+1); their dual vertices
    (T, d), where the d+1 affine functions tie; `good`, False for a facet whose sites
    are affinely dependent (no dual vertex); and nbr[t, j], the lower facet across
    the face opposite vertex j of facet t, or -1.
    """
    from scipy.spatial import ConvexHull

    P = chart.P
    b = chart.c + f
    N, d = P.shape
    if reuse and chart._triangulation is not None:
        out = _reuse_triangulation(chart._triangulation, P, b, chart.simplex)
        if out is not None:
            return out
        # An invalid cache cannot help this rebuild. Release it before Qhull
        # allocates another full triangulation.
        chart._triangulation = None
    D, bD = _enclosing_sites(P, b, chart.simplex)
    Pa = np.vstack([P, D])
    ba = np.concatenate([b, bD])
    hull = ConvexHull(np.column_stack([Pa, ba]), qhull_options="Qt Qbb Qc")
    lower = hull.equations[:, d] < -tol
    simp = hull.simplices[lower]
    remap = np.full(len(hull.simplices), -1, dtype=np.int64)
    remap[lower] = np.arange(int(lower.sum()))
    nbr = remap[hull.neighbors[lower]]
    del hull
    Y, good = _dual_vertices(Pa, ba, simp)
    if reuse:
        has = nbr >= 0
        back = np.full(nbr.shape, -1, dtype=np.int64)
        t_of = np.broadcast_to(np.arange(len(simp))[:, None], nbr.shape)[has]
        back[has] = np.argmax(nbr[nbr[has]] == t_of[:, None], axis=1)
        present = np.zeros(N, bool)
        present[simp[simp < N]] = True
        chart._triangulation = (simp, nbr, back, D, bD, bool(present.all()))
    return simp, Y, good, nbr


def _dual_vertices(Pa: np.ndarray, ba: np.ndarray, simp: np.ndarray):
    """Dual vertex of each lower facet: where its d+1 affine functions tie."""
    d = Pa.shape[1]
    M = Pa[simp[:, 1:]] - Pa[simp[:, :1]]
    rhs = ba[simp[:, :1]] - ba[simp[:, 1:]]
    det = np.linalg.det(M)
    good = np.abs(det) > 1e-12 * max(1.0, float(np.abs(Pa).max())) ** d
    Y = np.full((len(simp), d), np.nan)
    Y[good] = np.linalg.solve(M[good], rhs[good][..., None])[..., 0]
    return Y, good


def _reuse_triangulation(cached, P, b, V):
    """The cached triangulation, if it is still the regular one for lift b, else None."""
    simp, nbr, back, D, bD, complete = cached
    if not complete:
        return None  # a hidden site may have surfaced: no local test sees that
    span = max(float((P.max(axis=0) - P.min(axis=0)).max()), 1.0)
    need = float((V @ P.T + b).max()) - (V @ D.T).min(axis=0)
    if (bD < need + 0.5 * span).any():
        return None  # an enclosing site could reach the simplex
    Pa = np.vstack([P, D])
    ba = np.concatenate([b, bD])
    Y, good = _dual_vertices(Pa, ba, simp)
    if not good.all():
        return None
    has = nbr >= 0
    t = np.broadcast_to(np.arange(len(simp))[:, None], nbr.shape)[has]
    q = simp[nbr[has], back[has]]  # vertex of the neighbour opposite the shared face
    a = simp[t, 0]
    gap = np.einsum("ij,ij->i", Pa[q] - Pa[a], Y[t]) + (ba[q] - ba[a])
    if float(gap.min()) < -1e-13 * max(1.0, float(np.abs(ba).max())):
        return None  # a flip is due
    return simp, Y, good, nbr


def lower_envelope_1d(a: np.ndarray, m: np.ndarray, tol: float = 1e-14):
    """Pieces of the lower envelope s -> min_i (a_i + s m_i) on [0, 1].

    Returns (site, s_lo, s_hi), in increasing s, zero-length pieces dropped.  Only
    vertices of the convex hull of the points (m_i, a_i) can be minimisers, so the
    walk -- from the minimiser at s = 0 to the earliest crossing by a line of smaller
    slope, and so on -- runs over those alone.
    """
    from scipy.spatial import ConvexHull, QhullError

    cand = np.arange(len(a))
    if len(a) >= 3:
        with contextlib.suppress(QhullError):  # collinear points: walk them all
            cand = ConvexHull(np.column_stack([m, a])).vertices
    ca, cm = a[cand], m[cand]
    sites: list[int] = []
    lo: list[float] = []
    hi: list[float] = []
    best = np.flatnonzero(ca <= ca.min() + tol * max(1.0, abs(float(ca.min()))))
    cur = int(best[np.argmin(cm[best])])
    s = 0.0
    while True:
        idx = np.flatnonzero(cm < cm[cur])
        sx = (ca[idx] - ca[cur]) / (cm[cur] - cm[idx]) if len(idx) else np.empty(0)
        if not len(idx) or float(sx.min()) >= 1.0:
            sites.append(int(cand[cur]))
            lo.append(s)
            hi.append(1.0)
            break
        sj = max(float(sx.min()), s)
        near = idx[sx <= sj + 1e-15]  # several lines through one crossing
        if sj > s:
            sites.append(int(cand[cur]))
            lo.append(s)
            hi.append(sj)
        s, cur = sj, int(near[np.argmin(cm[near])])
    return np.array(sites, dtype=np.int64), np.array(lo), np.array(hi)


def _clip_segments(Y0: np.ndarray, Y1: np.ndarray, Aw: np.ndarray, bw: np.ndarray):
    """Liang-Barsky: the part s in [s0, s1] of each Y0 + s (Y1 - Y0) in {Aw x + bw >= 0}."""
    g0 = Y0 @ Aw.T + bw
    g1 = (Y1 - Y0) @ Aw.T
    with np.errstate(divide="ignore", invalid="ignore"):
        root = -g0 / g1
    s0 = np.maximum(np.where(g1 > 0, root, -np.inf).max(axis=1), 0.0)
    s1 = np.minimum(np.where(g1 < 0, root, np.inf).min(axis=1), 1.0)
    ok = (s1 > s0) & ~((g1 == 0) & (g0 < 0)).any(axis=1)
    return s0, s1, ok


def _cross3(u: np.ndarray, v: np.ndarray) -> np.ndarray:
    return np.stack(
        [
            u[:, 1] * v[:, 2] - u[:, 2] * v[:, 1],
            u[:, 2] * v[:, 0] - u[:, 0] * v[:, 2],
            u[:, 0] * v[:, 1] - u[:, 1] * v[:, 0],
        ],
        axis=1,
    )


def _wall_vertices(d: int) -> list[list[int]]:
    """Simplex vertices on each wall of `simplex_walls(d)`.

    Wall l < d is x_l = 0 (all vertices but e_l, row l + 1); wall d is
    sum x = 1 (all but the origin).
    """
    return [[v for v in range(d + 1) if v != (w + 1 if w < d else 0)] for w in range(d + 1)]


@jaxtyped(typechecker=beartype)
def clipped_cells(chart: Chart, f: WeightsF, want_hess: bool = True, tol: float = 1e-12):
    """Every cell of a chart, clipped to the chart simplex, in one vectorised pass.

    For d = 2 and 3.  The same quantities as `power_cells(chart, f)` -- per site the
    volume, the integral of its affine piece and the interface measures W -- read
    off one regular triangulation (`enclosed_triangulation`) with no per-cell loop,
    whether or not a cell meets the boundary of the simplex:

    * the dual edge of each (d-1)-simplex of the triangulation (the segment between
      the dual vertices of its two facets, where its d sites tie) is clipped to the
      simplex (Liang-Barsky); in d = 2 it is the interface of its two sites, in
      d = 3 an edge of the three interface faces through it;
    * the cells along each edge of the simplex come from the 1-d lower envelope of
      the affine functions there (`lower_envelope_1d`); in d = 2 those edges are the
      walls, and the envelope pieces are the cells' wall faces;
    * in d = 3 the face of sites (i, j) meets a wall w in one segment, whose ends are
      the vertices of that face on w -- ends of clipped dual edges lying on w, and
      breakpoints (i, j) of the envelope on the simplex edges of w; it is an edge of
      the interface face and of the wall faces (i, w), (j, w), which are completed by
      the envelope pieces.  A face can cross the simplex with none of its dual edges
      inside (cutting off a corner), so every edge of the triangulation is a
      candidate face, not only those met by a clipped dual edge;
    * a face's area and centroid follow by fanning its edges from the mean of their
      ends (inside the convex face), and a cell's volume and first moment by the
      divergence theorem, vol = sum_F h_F |F| / d over its faces, h_F the signed
      height of the face over a reference point (the mean of its face centres).

    Returns (vol, integ, W) for all N sites in the chart's normalised measure, W a
    symmetric (N, N) csr matrix (None without `want_hess`).  Raises RuntimeError on a
    lower facet without a dual vertex (affinely dependent sites); callers fall back
    to `power_cells`.
    """
    import scipy.sparse as sp

    P = chart.P
    b = chart.c + f
    N, d = P.shape
    if d not in (2, 3):
        raise ValueError("clipped_cells handles d = 2 and d = 3")
    V = chart.simplex
    Aw, bw = simplex_walls(d)
    nW = d + 1
    nrm_w = Aw / np.linalg.norm(Aw, axis=1)[:, None]  # inward unit normals of the walls
    simp, Y, good, nbr = enclosed_triangulation(chart, f, tol)
    if not good.all():
        raise RuntimeError("clipped_cells: a lower facet has affinely dependent sites")
    T = len(simp)

    # dual edges: pairs of adjacent lower facets, each pair once
    t1 = np.repeat(np.arange(T), d + 1)
    jv = np.tile(np.arange(d + 1), T)
    t2 = nbr.ravel()
    pick = t2 > t1
    t1, jv, t2 = t1[pick], jv[pick], t2[pick]
    cols = np.array([[c for c in range(d + 1) if c != j] for j in range(d + 1)])
    shared = np.sort(simp[t1[:, None], cols[jv]], axis=1)  # the common (d-1)-simplex
    real = (shared < N).all(axis=1)
    all_real = shared[real]
    s0, s1, ok = _clip_segments(Y[t1], Y[t2], Aw, bw)
    ok &= real
    shared, t1, t2, s0, s1 = shared[ok], t1[ok], t2[ok], s0[ok], s1[ok]
    dl = Y[t2] - Y[t1]
    p0 = Y[t1] + s0[:, None] * dl
    p1 = Y[t1] + s1[:, None] * dl
    del Y, t1, t2, jv, cols, s0, s1, dl, ok, real

    # envelope pieces along each edge of the simplex: (site, walls, ends)
    wv = _wall_vertices(d)
    env = []
    for va, vb in itertools.combinations(range(d + 1), 2):
        walls = [w for w in range(nW) if va in wv[w] and vb in wv[w]]
        u, v = V[va], V[vb]
        a_ = P @ u + b
        st, slo, shi = lower_envelope_1d(a_, P @ v + b - a_)
        env.append((st, walls, u + slo[:, None] * (v - u), u + shi[:, None] * (v - u)))

    if d == 2:
        # faces are segments: interfaces (i, j), and envelope pieces on the walls
        i, j = shared[:, 0], shared[:, 1]
        st = np.concatenate([e[0] for e in env])
        ww = np.concatenate([np.full(len(e[0]), e[1][0]) for e in env])
        q0 = np.vstack([e[2] for e in env])
        q1 = np.vstack([e[3] for e in env])
        nP = P[i] - P[j]
        nn = np.linalg.norm(nP, axis=1)
        nhat = nP / nn[:, None]
        L = np.linalg.norm(p1 - p0, axis=1)
        mid = 0.5 * (p0 + p1)
        wmid = 0.5 * (q0 + q1)
        cells = np.concatenate([i, j, st])
        normals = np.vstack([nhat, -nhat, -nrm_w[ww]])
        area = np.concatenate([L, L, np.linalg.norm(q1 - q0, axis=1)])
        cen = np.vstack([mid, mid, wmid])
        W_pairs, W_area, W_norm = (i, j), L, nn
    else:
        cells, normals, area, cen, W_pairs, W_area, W_norm = _clipped_faces_3d(
            P, N, Aw, bw, nrm_w, shared, p0, p1, all_real, env
        )

    # cells by the divergence theorem over their faces
    cnt = np.bincount(cells, minlength=N).astype(float)
    o = np.stack([np.bincount(cells, cen[:, c], N) for c in range(d)], axis=1)
    o /= np.maximum(cnt, 1)[:, None]
    h = np.einsum("ij,ij->i", normals, cen - o[cells])
    pv = h * area / d
    vol = np.bincount(cells, pv, N)
    pc = (o[cells] + d * cen) / (d + 1)  # centroid of the cone over the face
    mom = np.stack([np.bincount(cells, pv * pc[:, c], N) for c in range(d)], axis=1)
    pos = vol > 0
    cent = np.zeros((N, d))
    cent[pos] = mom[pos] / vol[pos, None]
    integ = np.where(pos, vol * (np.einsum("ij,ij->i", P, cent) + b), 0.0)
    W = None
    if want_hess:
        wgt = chart.weight * W_area / W_norm
        i, j = W_pairs
        W = sp.coo_matrix((np.r_[wgt, wgt], (np.r_[i, j], np.r_[j, i])), shape=(N, N)).tocsr()
    return np.where(pos, vol, 0.0) * chart.weight, integ * chart.weight, W


_FACE_FAN_CHUNK_ROWS = 65_536


def _face_fan_moments(parts, nF):
    """Accumulate face areas and centroids without replicating 3D segment arrays.

    Each part is (face ids, segment starts, segment ends). Preserve the original
    concatenation order in every bincount, including its floating-point sums.
    Only scalar weights span all segments; coordinate temporaries are chunked.
    """
    fid = np.concatenate([ids for ids, _, _ in parts])
    weights = np.empty(len(fid))
    cnt = np.bincount(fid, minlength=nF).astype(float)
    cF = np.empty((nF, 3))
    for c in range(3):
        offset = 0
        for ids, q0, q1 in parts:
            end = offset + len(ids)
            weights[offset:end] = q0[:, c] + q1[:, c]
            offset = end
        cF[:, c] = np.bincount(fid, weights, nF)
    cF /= np.maximum(2 * cnt, 1)[:, None]
    tri_area = np.empty(len(fid))
    offset = 0
    for ids, q0, q1 in parts:
        for lo in range(0, len(ids), _FACE_FAN_CHUNK_ROWS):
            hi = min(lo + _FACE_FAN_CHUNK_ROWS, len(ids))
            center = cF[ids[lo:hi]]
            tri_area[offset + lo : offset + hi] = 0.5 * np.linalg.norm(
                _cross3(q0[lo:hi] - center, q1[lo:hi] - center), axis=1
            )
        offset += len(ids)
    AF = np.bincount(fid, tri_area, nF)
    mF = np.empty((nF, 3))
    for c in range(3):
        offset = 0
        for ids, q0, q1 in parts:
            for lo in range(0, len(ids), _FACE_FAN_CHUNK_ROWS):
                hi = min(lo + _FACE_FAN_CHUNK_ROWS, len(ids))
                section = slice(offset + lo, offset + hi)
                weights[section] = tri_area[section] * (
                    (q0[lo:hi, c] + q1[lo:hi, c] + cF[ids[lo:hi], c]) / 3.0
                )
            offset += len(ids)
        mF[:, c] = np.bincount(fid, weights, nF)
    del weights, tri_area, fid, cnt
    has = AF > 0
    cenF = cF.copy()
    cenF[has] = mF[has] / AF[has, None]
    return AF, cenF, has


def _clipped_faces_3d(P, N, Aw, bw, nrm_w, tri3, p0, p1, all_real, env):
    """d = 3 faces for `clipped_cells`: (cell, outward normal, area, centroid) rows.

    Interface faces are numbered by the unique real edges of the triangulation, wall
    faces (i, w) by nE + i (d+1) + w.  Their edges: clipped dual edges (three faces
    each), face-wall segments (one interface face, two wall faces) and envelope
    pieces on the simplex edges (two wall faces).
    """
    d = 3
    nW = d + 1
    allp = np.concatenate([all_real[:, [0, 1]], all_real[:, [0, 2]], all_real[:, [1, 2]]])
    ukeys = np.unique(allp[:, 0].astype(np.int64) * N + allp[:, 1])
    del allp
    nE = len(ukeys)
    ei, ej = ukeys // N, ukeys % N
    E3 = len(tri3)
    pairs = np.concatenate([tri3[:, [0, 1]], tri3[:, [0, 2]], tri3[:, [1, 2]]])
    pinv = np.searchsorted(ukeys, pairs[:, 0].astype(np.int64) * N + pairs[:, 1])
    del pairs

    # vertices of interface faces on walls: (pair, wall, point)
    pt_pair, pt_wall, pt_xyz = [], [], []
    for pp in (p0, p1):
        rr, ww = np.nonzero(np.abs(pp @ Aw.T + bw) <= 1e-12)
        for c in range(3):
            pt_pair.append(pinv[c * E3 + rr])
            pt_wall.append(ww)
            pt_xyz.append(pp[rr])
    for st, walls, _q0, q1 in env:
        if len(st) < 2:
            continue
        a2 = np.minimum(st[:-1], st[1:])
        b2 = np.maximum(st[:-1], st[1:])
        key = a2.astype(np.int64) * N + b2
        pos = np.minimum(np.searchsorted(ukeys, key), nE - 1)
        hit = ukeys[pos] == key
        for w in walls:
            pt_pair.append(pos[hit])
            pt_wall.append(np.full(int(hit.sum()), w))
            pt_xyz.append(q1[:-1][hit])
    pp_ = np.concatenate(pt_pair)
    pw_ = np.concatenate(pt_wall)
    px_ = np.vstack(pt_xyz)
    # the face-wall segment of each (pair, wall): extreme vertices along its line
    gkey = pp_ * nW + pw_
    tpar = np.einsum("ij,ij->i", px_, _cross3(nrm_w[pw_], P[ei[pp_]] - P[ej[pp_]]))
    order = np.lexsort((tpar, gkey))
    gs = gkey[order]
    starts = np.flatnonzero(np.r_[True, gs[1:] != gs[:-1]])
    ends = np.r_[starts[1:], len(gs)]
    B_pair, B_wall = pp_[order[starts]], pw_[order[starts]]
    B_p0, B_p1 = px_[order[starts]], px_[order[ends - 1]]
    nd = np.linalg.norm(B_p1 - B_p0, axis=1) > 0
    B_pair, B_wall, B_p0, B_p1 = B_pair[nd], B_wall[nd], B_p0[nd], B_p1[nd]

    C_site = np.concatenate([e[0] for e in env])
    C_w1 = np.concatenate([np.full(len(e[0]), e[1][0]) for e in env])
    C_w2 = np.concatenate([np.full(len(e[0]), e[1][1]) for e in env])
    C_p0 = np.vstack([e[2] for e in env])
    C_p1 = np.vstack([e[3] for e in env])

    nF = nE + N * nW
    parts = (
        (pinv[:E3], p0, p1),
        (pinv[E3 : 2 * E3], p0, p1),
        (pinv[2 * E3 :], p0, p1),
        (B_pair, B_p0, B_p1),
        (nE + ei[B_pair] * nW + B_wall, B_p0, B_p1),
        (nE + ej[B_pair] * nW + B_wall, B_p0, B_p1),
        (nE + C_site * nW + C_w1, C_p0, C_p1),
        (nE + C_site * nW + C_w2, C_p0, C_p1),
    )
    AF, cenF, has = _face_fan_moments(parts, nF)

    fe = np.flatnonzero(has[:nE])
    fw = np.flatnonzero(has[nE:])
    nP = P[ei[fe]] - P[ej[fe]]
    nn = np.linalg.norm(nP, axis=1)
    nhat = nP / nn[:, None]
    cells = np.concatenate([ei[fe], ej[fe], fw // nW])
    normals = np.vstack([nhat, -nhat, -nrm_w[fw % nW]])
    area = np.concatenate([AF[fe], AF[fe], AF[nE + fw]])
    cen = np.vstack([cenF[fe], cenF[fe], cenF[nE + fw]])
    return cells, normals, area, cen, (ei[fe], ej[fe]), AF[fe], nn


# ---------------------------------------------------------------------------
# Qhull based dimension d >= 3
# ---------------------------------------------------------------------------


def _chart_vertex_covectors(chart: Chart) -> np.ndarray:
    """`simplex @ P.T`, cached on the chart.

    `cell_rows` forms A = P - P[i] afresh for every site, an (N, d) allocation
    per cell, and `candidate_sites` then contracts it against the d+1 simplex
    vertices.  Both depend on i only through the single row P[i], so the (d+1, N)
    contraction can be computed once per chart and the per-cell work becomes a
    broadcast subtraction.  The full A is never needed: only its rows at the
    handful of surviving candidates, which are formed directly.
    """
    cached = getattr(chart, "_vertex_covectors", None)
    if cached is None:
        cached = chart.simplex @ chart.P.T  # (d+1, N)
        chart._vertex_covectors = cached
    return cached


def cell_qhull(
    chart: Chart,
    f: WeightsF,
    i: int | np.integer,
    want_hess: bool,
    ranks: RankCache | None = None,
    facet_backend: str = "numpy",
    *,
    candidates: np.ndarray | None = None,
    interior: np.ndarray | None = None,
) -> CellResult:
    """Cell of site i in d >= 3 via HalfspaceIntersection from a Chebyshev centre.

    `candidates`, when given, must contain every site whose constraint can cut
    the cell (e.g. its neighbours from `regular_triangulation`); the scan of
    all N sites is then skipped.  `interior` is a point to try as the
    halfspace-intersection centre before the cached one and the LP.
    """
    from scipy.optimize import linprog
    from scipy.spatial import ConvexHull, HalfspaceIntersection, QhullError

    V = chart.simplex
    d = V.shape[1]
    Asx, bsx = simplex_walls(d)
    Vh = None

    if candidates is not None:
        cand = np.asarray(candidates, dtype=np.int64)
        cand = cand[cand != i]
        bc = (chart.c[cand] + f[cand]) - (chart.c[i] + f[i])
        Ac = chart.P[cand] - chart.P[i]
        s_c = V @ Ac.T + bc[None, :]
        # the same emptiness test and vertex screen as below, on the candidates
        if bool((s_c < 0).all(axis=0).any()):
            return 0.0, 0.0, None
        keep = s_c.min(axis=0) < 1e-12
        cand = cand[keep]
        A = np.vstack([Asx, Ac[keep]])
        b = np.concatenate([bsx, bc[keep]])
    else:
        b_all = (chart.c + f) - (chart.c[i] + f[i])
        s_at_v = _chart_vertex_covectors(chart) - (V @ chart.P[i])[:, None] + b_all[None, :]
        # An affine function negative at every vertex of the simplex is negative on
        # it, so a single competitor beating i at all d+1 vertices empties the cell.
        # Cheap, and it is the common case away from the optimum -- at theta = 0
        # nearly every (chart, site) pair is empty, and each one was paying a
        # Chebyshev LP to find that out.  Sound but not complete: cells emptied by
        # several constraints jointly still fall through to the LP.
        if bool((s_at_v < 0).all(axis=0).any()):
            return 0.0, 0.0, None

        cand = np.flatnonzero(s_at_v.min(axis=0) < 1e-12)
        cand = cand[cand != i]

        def rows(idx):
            return chart.P[idx] - chart.P[i]

        if len(cand) > 4 * (d + 1):
            order = _order_candidates(s_at_v, cand, i, chart, ranks)
            head = order[: 4 * (d + 1)]
            Ah = np.vstack([Asx, rows(head)])
            bh = np.concatenate([bsx, b_all[head]])
            _, Vh = reduce_constraints(Ah, bh)
            if len(Vh):
                tail = order[4 * (d + 1) :]
                keep = (Vh @ rows(tail).T + b_all[tail]).min(axis=0) < 1e-10
                cand = np.concatenate([head, tail[keep]])

        A = np.vstack([Asx, rows(cand)])
        b = np.concatenate([bsx, b_all[cand]])

    normA = np.linalg.norm(A, axis=1)

    def _chebyshev() -> np.ndarray | None:
        c = np.zeros(d + 1)
        c[-1] = -1.0
        A_ub = np.hstack([-A, normA[:, None]])
        bounds = [(None, None)] * d + [(0, None)]
        res = linprog(c, A_ub=A_ub, b_ub=b, bounds=bounds, method="highs")
        if not res.success or res.x[-1] < 1e-10:
            return None
        return res.x[:-1]

    # The Chebyshev LP is a four-variable problem and scipy's HiGHS plumbing
    # costs ~20ms of setup on it, which at M cells times five charts times a
    # Newton step dominates the solve.  Between iterations the cells barely
    # move, so the previous centre is nearly always still comfortably interior:
    # keep it, check its depth, and only pay for the LP when it fails.  A
    # threshold of 1e-6 is far stricter than the 1e-10 the LP itself accepts,
    # so a point that passes is one the Chebyshev centre would also have given.
    cache = getattr(chart, "_interior", None)
    if cache is None:
        cache = chart._interior = {}
    key = int(i)
    interior_point, reused = None, False
    for x in (
        cache.get(key),
        interior,
        Vh.mean(axis=0) if Vh is not None and len(Vh) else None,
    ):
        # The head polytope's vertices are already computed by the pruning pass,
        # and their centroid is usually interior to the cell too; trying it
        # costs one dot product against an LP that costs twenty milliseconds.
        if x is not None and ((A @ x + b) / normA).min() > 1e-6:
            interior_point, reused = np.asarray(x, float), True
            break
    if interior_point is None:
        interior_point = _chebyshev()
        if interior_point is None:
            cache.pop(key, None)
            return 0.0, 0.0, None
        cache[key] = interior_point

    halfspaces = np.hstack([-A, -b[:, None]])
    hs = None
    while True:
        try:
            hs = HalfspaceIntersection(halfspaces, interior_point)
            break
        except QhullError:
            # A reused centre can be shallower than the true one, so before
            # declaring the cell degenerate retry once from the Chebyshev
            # centre; the outcome then matches the LP-every-time path exactly.
            if reused:
                cache.pop(key, None)
                interior_point, reused = _chebyshev(), False
                if interior_point is not None:
                    cache[key] = interior_point
                    continue
            # Qhull wants the interior point CLEARLY inside, by a tolerance
            # looser than the 1e-10 Chebyshev guard above, so a sliver cell can
            # pass the guard and still be rejected.  Report it degenerate,
            # exactly as the guard does: the gradient then pushes the weights
            # away from it.  These are transients of the optimisation, not
            # features of the solution -- at n=5, k=9 it fires twice in 7650
            # calls and the solve still reaches equal volumes to 5.9e-13.
            return 0.0, 0.0, None
    Vv = hs.intersections

    if len(Vv) <= d:
        return 0.0, 0.0, None

    hull = ConvexHull(Vv)
    vol = hull.volume

    if vol <= 0:
        return 0.0, 0.0, None

    ns = len(Asx)
    agg_weights, centroid, tot_vol = process_facets(
        Vv, hull.simplices, A, b, normA, ns, backend=facet_backend
    )

    if tot_vol > 0:
        centroid /= tot_vol
    else:
        centroid = Vv.mean(axis=0)

    integ = vol * (chart.P[i] @ centroid + chart.c[i] + f[i])

    hess = None
    if want_hess:
        hess = {}
        for j in range(ns, len(A)):
            w = agg_weights[j]
            if w > 0:
                key = int(cand[j - ns])
                hess[key] = float(w) * chart.weight

    return float(vol) * chart.weight, float(integ) * chart.weight, hess


# ---------------------------------------------------------------------------
# facet aggregation over a Qhull triangulation (numpy default, jax opt-in)
# ---------------------------------------------------------------------------


def _process_facets_numpy(
    Vv: np.ndarray,
    simplices: np.ndarray,
    A: np.ndarray,
    b: np.ndarray,
    normA: np.ndarray,
    ns: int,
) -> tuple[np.ndarray, np.ndarray, float]:
    """Facet measures, centroid numerator and fan volume, in numpy.

    Each hull simplex is booked to the nearest *site* constraint, provided it
    is tight there; the chart walls (rows < ns) are never candidates.  A
    facet on a wall that a site constraint also reproduces is the fold
    interface with that site (see `_wall_partners`), so letting the wall win
    a tie -- which it did whenever rounding favoured it -- lost the interface.
    """
    d = Vv.shape[1]
    pts_all = Vv[simplices]
    c_f_all = pts_all.mean(axis=1)
    s_all = c_f_all @ A.T + b
    j_all = ns + np.argmin(np.abs(s_all[:, ns:]), axis=1)
    s_min = np.abs(s_all[np.arange(s_all.shape[0]), j_all])

    valid = s_min <= 1e-8

    M_all = pts_all[valid, 1:] - pts_all[valid, 0:1]
    MMT = np.einsum("nij,nkj->nik", M_all, M_all)
    dets = np.linalg.det(MMT)
    vol_d1_all = np.sqrt(np.abs(dets)) / math.factorial(d - 1)

    weights = vol_d1_all / normA[j_all[valid]]

    aggregated_weights = np.zeros(A.shape[0])
    np.add.at(aggregated_weights, j_all[valid], weights)

    p0 = Vv[0]
    M_d = pts_all - p0
    w_d = np.abs(np.linalg.det(M_d)) / math.factorial(d)
    w_d_valid = w_d > 0
    centroid = np.sum(
        w_d[w_d_valid, None] * (pts_all[w_d_valid].sum(axis=1) + p0) / (d + 1), axis=0
    )
    tot_vol = np.sum(w_d[w_d_valid])

    return aggregated_weights, centroid, tot_vol


_JAX_PROCESS_FACETS = None


def _jax_process_facets():
    """Lazily build the jitted JAX facet aggregator (explicit opt-in backend).

    Sets XLA_PYTHON_CLIENT_PREALLOCATE=false and forces the CPU platform, but
    only when the JAX backend is actually requested -- importing this module
    has no JAX side effects.
    """
    global _JAX_PROCESS_FACETS
    if _JAX_PROCESS_FACETS is None:
        os.environ.setdefault("XLA_PYTHON_CLIENT_PREALLOCATE", "false")
        try:
            import jax  # pyrefly: ignore[missing-import]
            import jax.numpy as jnp  # pyrefly: ignore[missing-import]
        except ImportError as exc:
            raise ImportError("facet_backend='jax' requires the optional 'jax' extra") from exc
        jax.config.update("jax_platform_name", "cpu")

        @jax.jit
        def _process(Vv, simplices, A, b, normA, ns):
            d = Vv.shape[1]
            pts_all = Vv[simplices]
            c_f_all = pts_all.mean(axis=1)
            s_all = jnp.dot(c_f_all, A.T) + b
            # nearest tight *site* constraint; walls never win (see numpy path).
            # ns is traced under jit, so mask the wall columns instead of slicing.
            is_wall = jnp.arange(A.shape[0])[None, :] < ns
            j_all = jnp.argmin(jnp.where(is_wall, jnp.inf, jnp.abs(s_all)), axis=1)
            s_min = jnp.abs(s_all[jnp.arange(s_all.shape[0]), j_all])

            valid = s_min <= 1e-8

            M_all = pts_all[:, 1:] - pts_all[:, 0:1]
            MMT = jnp.einsum("nij,nkj->nik", M_all, M_all)
            dets = jnp.linalg.det(MMT)
            vol_d1_all = jnp.sqrt(jnp.abs(dets)) / math.factorial(d - 1)

            weights = vol_d1_all / normA[j_all]
            weights = jnp.where(valid, weights, 0.0)

            aggregated_weights = jax.ops.segment_sum(weights, j_all, num_segments=A.shape[0])

            # Centroid integration
            p0 = Vv[0]
            M_d = pts_all - p0
            w_d = jnp.abs(jnp.linalg.det(M_d)) / math.factorial(d)

            tot_vol = jnp.sum(w_d)
            centroid = jnp.sum(w_d[:, None] * (pts_all.sum(axis=1) + p0) / (d + 1), axis=0)

            return aggregated_weights, centroid, tot_vol

        _JAX_PROCESS_FACETS = _process
    return _JAX_PROCESS_FACETS


def process_facets(
    Vv: np.ndarray,
    simplices: np.ndarray,
    A: np.ndarray,
    b: np.ndarray,
    normA: np.ndarray,
    ns: int,
    backend: str = "numpy",
) -> tuple[np.ndarray, np.ndarray, float]:
    """Aggregate per-constraint facet measures over a hull triangulation.

    Given the vertices `Vv` of a cell and the (d-1)-simplices of its convex
    hull, attribute each simplex to the nearest constraint hyperplane and
    return (per-constraint measures vol_{d-1}/|A_j|, centroid numerator,
    fan volume).  Constraints with index < ns are the chart simplex walls and
    are excluded.  backend="jax" uses the jitted JAX aggregator instead.
    """
    if backend == "jax":
        import jax.numpy as jnp  # pyrefly: ignore[missing-import]

        fn = _jax_process_facets()
        agg, centroid, tot_vol = fn(
            jnp.array(Vv),
            jnp.array(simplices),
            jnp.array(A),
            jnp.array(b),
            jnp.array(normA),
            ns,
        )
        return np.asarray(agg), np.asarray(centroid), float(tot_vol)
    if backend != "numpy":
        raise ValueError(f"unknown facet backend {backend!r}; use 'numpy' or 'jax'")
    return _process_facets_numpy(Vv, simplices, A, b, normA, ns)


# ---------------------------------------------------------------------------
# general dimension: divergence recursion
# ---------------------------------------------------------------------------


def cell_general(chart: Chart, f: WeightsF, i: int | np.integer, want_hess: bool) -> CellResult:
    """Cell of site i in any dimension via the divergence-theorem recursion."""
    A_all, b_all = cell_rows(chart, f, i)  # (N, d)
    V = chart.simplex
    # simplex constraints: x_l >= 0 and 1 - sum x <= ... encoded as rows
    d = V.shape[1]
    Asx, bsx = simplex_walls(d)
    # prune: a site can only cut the cell if it beats i at a simplex vertex
    cand, s_at_v = candidate_sites(V, A_all, b_all, i)
    if len(cand) > 4 * (d + 1):  # second pruning pass
        order = cand[np.argsort(s_at_v[:, cand].min(axis=0))]
        head = order[: 4 * (d + 1)]
        Ah = np.vstack([Asx, A_all[head]])
        bh = np.concatenate([bsx, b_all[head]])
        _, Vh = reduce_constraints(Ah, bh)
        if len(Vh):
            tail = order[4 * (d + 1) :]
            keep = (Vh @ A_all[tail].T + b_all[tail]).min(axis=0) < 1e-10
            cand = np.concatenate([head, tail[keep]])
    A = np.vstack([Asx, A_all[cand]])
    b = np.concatenate([bsx, b_all[cand]])
    keep, Vv = reduce_constraints(A, b)
    if len(Vv) < d + 1:
        return 0.0, 0.0, None
    # keep is ascending, so the kept chart walls are its leading rows
    n_walls = int(np.sum(keep < len(Asx)))
    vol, W = volume_and_facets(A[keep], b[keep], d, want_facets=want_hess, n_walls=n_walls)
    if vol <= 0:
        return 0.0, 0.0, None
    cen = Vv.mean(axis=0)  # exact for simplices,
    if len(Vv) > d + 1:  # otherwise centroid by
        cen = _polytope_centroid(Vv, A[keep], b[keep], d, vol)  # moment integration
    integ = vol * (chart.P[i] @ cen + chart.c[i] + f[i])
    hess = None
    if want_hess:
        hess = {}
        ns = len(Asx)
        for pos, j in enumerate(keep):
            if j < ns or W[pos] == 0:
                continue
            key = int(cand[j - ns])
            hess[key] = hess.get(key, 0.0) + float(W[pos]) * chart.weight
    return float(vol) * chart.weight, float(integ) * chart.weight, hess


# ---------------------------------------------------------------------------
# dispatcher
# ---------------------------------------------------------------------------


@jaxtyped(typechecker=beartype)
def laguerre_cell(
    chart: Chart,
    f: WeightsF,
    i: int | np.integer,
    want_hess: bool,
    *,
    backend: str = "auto",
    ranks: RankCache | None = None,
    facet_backend: str = "numpy",
    candidates: np.ndarray | None = None,
    fold_walls: bool = True,
    interior: np.ndarray | None = None,
) -> CellResult:
    """Cell of site i on `chart`: (volume, integral of the envelope, W by site).

    Dispatches to a specialised exact routine in dim 1 and 2 and to the
    general divergence recursion otherwise; `backend='general'` forces the
    latter everywhere, which is the cross-check used in the test suite.  A
    Qhull failure in dim >= 3 is logged and falls back to the recursion.
    `candidates` (every site that can cut the cell) is honoured by the d = 2
    and Qhull routines, `interior` (a first centre to try) by the Qhull one,
    and `fold_walls` by the d = 2 routine (see `cell_2d`); dimension 1 and the
    recursion screen candidates themselves and book no wall edges.
    """
    d = chart.simplex.shape[1]
    if backend != "general":
        if d == 1:
            return cell_1d(chart, f, i, want_hess)
        if d == 2:
            return cell_2d(
                chart, f, i, want_hess, ranks, candidates=candidates, fold_walls=fold_walls
            )
        if d >= 3:
            return _qhull_cell(chart, f, i, want_hess, ranks, facet_backend, candidates, interior)
    return cell_general(chart, f, i, want_hess)


def _qhull_cell(chart, f, i, want_hess, ranks, facet_backend, candidates, interior) -> CellResult:
    """`cell_qhull`, falling back to the divergence recursion if Qhull fails.

    Undecorated, for the per-cell loop of `power_cells`; `laguerre_cell` is the
    type-checked public entry.
    """
    try:
        return cell_qhull(
            chart,
            f,
            i,
            want_hess,
            ranks,
            facet_backend=facet_backend,
            candidates=candidates,
            interior=interior,
        )
    except Exception:
        logger.warning(
            "Qhull cell failed for site %d on chart %s; falling back to the divergence recursion",
            i,
            chart.label,
            exc_info=True,
        )
    return cell_general(chart, f, i, want_hess)
