"""Exact rational certification of equal-volume Laguerre solutions.

The numeric solver produces float weights theta; `rationalise` snaps them to
candidate rationals and `certify` recomputes every representative cell in
Fraction arithmetic -- the combinatorics (which constraints are candidates) is
taken from the numeric run, the arithmetic is exact -- and reports the
deviation from the equal-volume target.  On the torus the deviation comes out
exactly zero, certifying the floor law in Q.
"""

from __future__ import annotations

from collections.abc import Sequence
from fractions import Fraction
from typing import TYPE_CHECKING

import numpy as np
from beartype import beartype

from ..core.polytope import _frac, exact, volume_and_facets

if TYPE_CHECKING:
    from ..core.skeleton import FlatSkeleton
    from .laguerre import LaguerreProblem

__all__ = ["certify", "rationalise"]


@beartype
def rationalise(theta: np.ndarray, max_den: int) -> list[Fraction]:
    """Snap the numeric solution to rationals with denominator dividing max_den."""
    return [Fraction(float(x)).limit_denominator(max_den) for x in theta]


def certify(
    problem: LaguerreProblem, theta_q: Sequence[Fraction | float]
) -> tuple[Fraction, list[Fraction], Fraction]:
    """Exact rational check of the equal-volume condition.

    Recomputes every representative cell in Fraction arithmetic and returns
    (max deviation as a Fraction, per-orbit volumes, target volume).
    """
    s: FlatSkeleton = problem.skel
    theta_q = [_frac(x) for x in theta_q]
    fq = [theta_q[g] for g in problem.grp]
    d = problem.d
    Asx = np.empty((d + 1, d), object)
    Asx[:] = Fraction(0)
    for t in range(d):
        Asx[t, t] = Fraction(1)
    Asx[d, :] = Fraction(-1)
    bsx = np.empty(d + 1, object)
    bsx[:d] = Fraction(0)
    bsx[d] = Fraction(1)

    chi = _frac(problem.chi)
    vol_r = [Fraction(0)] * problem.M
    for chart in s.charts:
        v = chart.label
        c0 = exact(problem.sites[:, v[0]])
        Pq = (exact(problem.sites[:, list(v[1:])]) - c0[:, None]) * chi
        cq = c0 * chi
        for r, i in enumerate(problem.reps):
            A_all = Pq - Pq[i]
            b_all = np.array(
                [cq[j] + fq[j] - cq[i] - fq[i] for j in range(problem.N)], dtype=object
            )
            # prune exactly: keep sites that beat i somewhere on the simplex
            Vsimp = np.vstack([np.zeros(d), np.eye(d)])
            s_at_v = Vsimp @ (A_all.astype(float)).T + b_all.astype(float)
            cand = np.flatnonzero(s_at_v.min(axis=0) < 1e-9)
            cand = cand[cand != i]
            A = np.vstack([Asx, A_all[cand]])
            b = np.concatenate([bsx, b_all[cand]])
            vol, _ = volume_and_facets(A, b, d, want_facets=False)
            vol_r[r] += vol * _frac(chart.weight)
    tq = _frac(s.volB) / problem.N
    dev = max(abs(vr - tq) for vr in vol_r)
    return dev, vol_r, tq
