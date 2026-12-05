"""Convex polytopes in H-representation, any dimension, float or exact rational.

    P = { x in R^d : A x + b >= 0 }.

Volume by the divergence theorem with reference point 0:

    d * vol_d(P) = sum_j b_j * W_j,        W_j := vol_{d-1}(F_j) / |A_j|,

where F_j = P n {A_j x + b_j = 0}.  The identity holds for any reference point
(the integrand (x-p).n is constant on each facet), so taking p = 0 costs
nothing and removes the need for an interior point.

W_j is exactly the quantity the optimal-transport Hessian needs: relaxing
constraint j outward by delta grows P by W_j * delta at first order.  It is
also *rational*.  Eliminating a variable i with A_{j,i} != 0 from the
hyperplane A_j x + b_j = 0 gives a (d-1)-dimensional H-representation Q with
vol_{d-1}(F_j) = vol_{d-1}(Q) * |A_j| / |A_{j,i}|, hence

    W_j = vol_{d-1}(Q) / |A_{j,i}|,

with no square roots anywhere.  So one code path serves both the float inner
loop and exact certification in Fraction arithmetic.

Empty polytopes need no special handling: every facet of an empty polytope is
empty, so the recursion returns 0 by itself.
"""

from __future__ import annotations

import itertools
from fractions import Fraction
from typing import overload

import numpy as np
from beartype import beartype

__all__ = ["exact", "reduce_constraints", "vertices", "volume_and_facets"]


# ---------------------------------------------------------------------------
# numeric front end
# ---------------------------------------------------------------------------


@beartype
def vertices(A: np.ndarray, b: np.ndarray, tol: float = 1e-11):
    """Vertices of {A x + b >= 0} by enumerating d-subsets of tight constraints.

    Returns (V, binding) with V of shape (nv, d) and `binding` the boolean mask
    of constraints tight at some vertex.  Only used for pruning and diagnostics,
    so the O(m^d) enumeration is acceptable on the small pruned systems it sees.
    """
    m, d = A.shape
    if m < d:
        return np.zeros((0, d)), np.zeros(m, bool)
    idx = np.array(list(itertools.combinations(range(m), d)), dtype=np.intp)
    Asub = A[idx]  # (nc, d, d)
    bsub = b[idx]  # (nc, d)
    det = np.linalg.det(Asub)
    ok = np.abs(det) > 1e-12 * np.maximum(1.0, np.abs(Asub).max(axis=(1, 2))) ** d
    if not ok.any():
        return np.zeros((0, d)), np.zeros(m, bool)
    X = np.full((len(idx), d), np.nan)
    X[ok] = np.linalg.solve(Asub[ok], -bsub[ok][..., None])[..., 0]
    slack = X @ A.T + b  # (nc, m)
    scale = np.maximum(1.0, np.abs(A).max(axis=1) * np.abs(X).max(axis=1, keepdims=True))
    feas = ok & np.all(slack >= -tol * scale, axis=1)
    V = X[feas]
    if len(V) == 0:
        return V, np.zeros(m, bool)
    s = V @ A.T + b
    binding = np.any(np.abs(s) <= tol * np.maximum(1.0, np.abs(s).max()), axis=0)
    return V, binding


@beartype
def reduce_constraints(A: np.ndarray, b: np.ndarray, tol: float = 1e-11):
    """Drop constraints that touch no vertex.  Returns (keep_idx, V)."""
    V, binding = vertices(A, b, tol)
    return np.where(binding)[0], V


# ---------------------------------------------------------------------------
# the recursion (works for float ndarrays and for object arrays of Fraction)
# ---------------------------------------------------------------------------


def _is_exact(A: np.ndarray) -> bool:
    return A.dtype == object


def _dedupe(A, b, exact_mode: bool):
    """Group constraints defining the same halfspace.

    The divergence sum runs over *facets*, so coincident hyperplanes (sites
    tied with each other, or a site reproducing a wall of the chart simplex)
    must be merged or their facet is counted once per constraint.  Rows are
    normalised by the absolute value of their first nonzero entry, which keeps
    opposite halfspaces distinct.

    In floating point an entry below 1e-12 of the largest counts as zero: a
    constraint parallel to the hyperplane just projected onto comes back as
    rounding noise, and read as a genuine normal it would cut the facet at an
    arbitrary place.  Exact (Fraction) input is untouched.

    Returns (reps, groups, infeasible, flat).  `flat` means two constraints
    bound opposite sides of one hyperplane, so the polytope lies inside it and
    has no d-volume -- the divergence terms of its two sides cancel exactly,
    but in floating point one side can be judged empty and the other not.
    """
    m, d = A.shape
    eps_a = eps_b = 0
    if not exact_mode and m:
        eps_a = 1e-12 * max(1.0, float(np.abs(A).max()))
        eps_b = 1e-12 * max(1.0, float(np.abs(b).max()))
    keys, groups, reps = {}, [], []
    for j in range(m):
        row = A[j]
        nz = next((t for t in range(d) if abs(row[t]) > eps_a), None)
        if nz is None:
            if b[j] < -eps_b:
                return None, None, True, False
            continue  # trivial constraint
        s = abs(row[nz])
        if exact_mode:
            key = (*tuple(Fraction(row[t]) / s for t in range(d)), Fraction(b[j]) / s)
        else:
            key = (
                *tuple(round(float(row[t]) / float(s), 10) for t in range(d)),
                round(float(b[j]) / float(s), 10),
            )
        g = keys.get(key)
        if g is None:
            keys[key] = len(reps)
            reps.append(j)
            groups.append([j])
        else:
            groups[g].append(j)
    flat = any(tuple(-x for x in key) in keys for key in keys)
    return reps, groups, False, flat


@beartype
def volume_and_facets(
    A: np.ndarray, b: np.ndarray, d: int, want_facets: bool = True, *, n_walls: int = 0
):
    """Return (vol_d(P), W) with W[j] = vol_{d-1}(F_j)/|A_j|.

    A: (m, d), b: (m,).  Pass Fraction-valued object arrays for exact output.
    When several constraints define the same facet, its measure is shared
    equally among them so that the result stays S_n-equivariant.

    The first `n_walls` rows may be declared frame walls (the chart simplex).
    A facet that a wall shares with site constraints is then booked to the
    sites alone, each with the full measure in its own normalisation
    vol_{d-1}(F)/|A_t| (divided among the sites if several): it is a fold
    interface lying on a ridge, and its measure is a derivative of the cell
    volume in that site's weight, which the wall has none of.  The default
    n_walls = 0 is the plain equal share.
    """
    m = len(b)
    exact_mode = _is_exact(A)
    zero = Fraction(0) if exact_mode else 0.0

    if d == 0:
        feasible = all(bj >= 0 for bj in b) if m else True
        v = (Fraction(1) if exact_mode else 1.0) if feasible else zero
        return v, None

    if d == 1:
        a1 = A[:, 0]
        eps_a = eps_b = 0
        if not exact_mode and m:
            eps_a = 1e-12 * max(1.0, float(np.abs(a1).max()))
            eps_b = 1e-12 * max(1.0, float(np.abs(b).max()))
        lo, hi = None, None
        jlo = jhi = -1
        for j in range(m):
            aj, bj = a1[j], b[j]
            if abs(aj) <= eps_a:
                if bj < -eps_b:
                    return zero, (np.zeros(m, object) if exact_mode else np.zeros(m))
                continue
            if aj > 0:
                x = -bj / aj
                if lo is None or x > lo:
                    lo, jlo = x, j
            else:
                x = -bj / aj
                if hi is None or x < hi:
                    hi, jhi = x, j
        if lo is None or hi is None or hi <= lo:
            return zero, (np.zeros(m, object) if exact_mode else np.zeros(m))
        W = np.zeros(m, object) if exact_mode else np.zeros(m)
        if exact_mode:
            W[:] = Fraction(0)
        if want_facets:
            if jlo >= 0:
                W[jlo] = 1 / abs(a1[jlo])
            if jhi >= 0:
                W[jhi] = 1 / abs(a1[jhi])
        return hi - lo, W

    # general d: one recursion per *distinct* candidate facet
    W = np.zeros(m, object) if exact_mode else np.zeros(m)
    if exact_mode:
        W[:] = Fraction(0)
    reps, groups, infeasible, flat = _dedupe(A, b, exact_mode)
    if infeasible or (flat and not exact_mode):
        return zero, (W if want_facets else None)
    # Both are set whenever the system is feasible.
    assert reps is not None
    assert groups is not None
    total = zero
    for j, grp in zip(reps, groups, strict=True):
        row = A[j]
        i = int(np.argmax([abs(x) for x in row]))
        if row[i] == 0:
            continue
        keep = np.array([t for t in range(m) if t not in grp], dtype=np.intp)
        Ao, bo = A[keep], b[keep]
        piv = Ao[:, i] / row[i]
        cols = [c for c in range(d) if c != i]
        Ap = Ao[:, cols] - np.outer(piv, row[cols])
        bp = bo - piv * b[j]
        sub, _ = volume_and_facets(Ap, bp, d - 1, want_facets=False)
        if sub == 0:
            continue
        Wj = sub / abs(row[i])
        total = total + b[j] * Wj
        if want_facets:
            sites = [t for t in grp if t >= n_walls]
            if sites and len(sites) < len(grp):
                # wall-coincident facet: A[t] = lam A[j], lam > 0, so the site's
                # own measure is vol(F)/|A[t]| = Wj / lam
                for t in sites:
                    W[t] = Wj / (A[t][i] / row[i]) / len(sites)
            else:
                share = Wj / len(grp)
                for t in grp:
                    W[t] = share
    vol = total / d
    return vol, (W if want_facets else None)


# ---------------------------------------------------------------------------
# exact helpers
# ---------------------------------------------------------------------------


def _frac(v) -> Fraction:
    """Fraction with pure-Python int parts (numpy scalars break Fraction.__hash__)."""
    if isinstance(v, Fraction):
        return Fraction(int(v.numerator), int(v.denominator))
    if isinstance(v, (int, np.integer)):
        return Fraction(int(v), 1)
    f = Fraction(float(v)).limit_denominator(10**12)
    return Fraction(int(f.numerator), int(f.denominator))


@overload
def exact(x: np.ndarray) -> np.ndarray: ...
@overload
def exact(x: float | int | Fraction) -> Fraction: ...
def exact(x):
    """Convert an array (or scalar) to Fraction object dtype."""
    if np.isscalar(x):
        return _frac(x)
    a = np.asarray(x)
    out = np.empty(a.shape, dtype=object)
    flat = out.reshape(-1)
    for i, v in enumerate(a.reshape(-1)):
        flat[i] = _frac(v)
    return out
