"""The interface Hessian W of the cell routines is the derivative of the volumes.

Pins three defects fixed on 25 September 2026:

* 2-d clipping booked a new interface to the wrong site when the cut line
  passed exactly through a vertex -- exact at symmetric weights, where the
  constraints of a fold pair meet on the ridge;
* an interface lying on a ridge (a fold pair) was lost to the chart wall, or
  split with it by the general recursion;
* the float divergence recursion gave flat polytopes a volume, which made the
  general backend unable to solve (n, k) = (5, 3).
"""

import numpy as np
import pytest

from posture.core.cells import clip_halfplane, laguerre_cell
from posture.core.polytope import volume_and_facets
from posture.solver.laguerre import LaguerreProblem


def test_clip_vertex_on_the_cut_line_takes_the_new_tag():
    """The edge leaving a vertex on the cut line runs along the cut."""
    square = np.array([[0.0, 0.0], [1.0, 0.0], [1.0, 1.0], [0.0, 1.0]])
    # keep x + y <= 1: the cut passes exactly through (1, 0) and (0, 1)
    out, labels, empty = clip_halfplane(square, [10, 11, 12, 13], np.array([-1.0, -1.0]), 1.0, 99)
    assert not empty
    k = int(np.flatnonzero(np.all(np.isclose(out, [1.0, 0.0]), axis=1))[0])
    assert labels[k] == 99
    assert sorted(labels) == [10, 13, 99]


def test_flat_polytope_has_no_volume():
    """A slab of zero thickness has no volume, whatever the rounding.

    The slab n.x = c is cut out of the unit cube by two opposite constraints,
    the second a rescaled copy of the first.  With a generic normal the
    projection onto either side leaves rounding noise in the other, which
    the recursion used to read as a genuine constraint (it gave 87 of these
    200 slabs a volume).
    """
    cube = np.array(
        [[1, 0, 0], [0, 1, 0], [0, 0, 1], [-1, 0, 0], [0, -1, 0], [0, 0, -1]], dtype=float
    )
    rng = np.random.default_rng(7)
    for _ in range(200):
        nrm = rng.uniform(0.2, 1.5, 3)
        lam = rng.uniform(0.5, 3.0)
        c = float(nrm @ rng.uniform(0.3, 0.7, 3))
        A = np.vstack([cube, nrm, -lam * nrm])
        b = np.array([0, 0, 0, 1, 1, 1, -c, lam * c], dtype=float)
        vol, _ = volume_and_facets(A, b, 3)
        assert abs(vol) < 1e-12


def _orbit_jacobian(P, h=1e-6):
    J = np.zeros((P.M, P.M))
    for s in range(P.M):
        e = np.zeros(P.M)
        e[s] = h
        vp = P.evaluate(P.theta + e, want_hess=False)[3]
        vm = P.evaluate(P.theta - e, want_hess=False)[3]
        J[:, s] = P.counts * (vp - vm) / (2 * h)
    return J


@pytest.mark.parametrize(("n", "k"), [(4, 4), (5, 3)])
def test_orbit_hessian_is_the_volume_jacobian(n, k):
    """The solver's Hessian equals central differences of the orbit volumes."""
    P = LaguerreProblem(n, k).solve(tol=1e-13, maxit=4000)
    _, _, H, _ = P.evaluate(P.theta, want_hess=True)
    assert H is not None
    assert np.max(np.abs(np.asarray(H.todense()) - _orbit_jacobian(P))) < 1e-7


@pytest.mark.parametrize(
    ("n", "k", "backend"), [(4, 3, "auto"), (4, 3, "general"), (5, 3, "auto"), (5, 3, "general")]
)
def test_fold_interfaces_are_in_the_site_hessian(n, k, backend):
    """Across a ridge, W of a fold pair is the full interface measure.

    The interface of two sites swapped by a coordinate transposition lies on
    the ridge between their facets.  Summed over charts, W must match the
    central difference of the total cell volume in the partner's weight.
    """
    P = LaguerreProblem(n, k, backend=backend).solve(tol=1e-13, maxit=4000)
    f = P.theta[P.grp]
    P.ensure_ranks(np.arange(P.N))

    def cell(ch, ff, i, hess):
        return laguerre_cell(ch, ff, int(i), hess, backend=backend, ranks=P.rank_cache)

    h = 1e-6
    checked = 0
    for i in P.reps:
        W: dict[int, float] = {}
        for ch in P.skel.charts:
            for j, w in (cell(ch, f, i, True)[2] or {}).items():
                W[j] = W.get(j, 0.0) + w
        same_orbit = np.flatnonzero(P.grp == P.grp[i])
        near = np.abs(P.sites[same_orbit] - P.sites[i]).sum(axis=1) <= 4
        for j in same_orbit[near]:
            if j == i:
                continue
            fp, fm = f.copy(), f.copy()
            fp[j] += h
            fm[j] -= h
            vp = sum(cell(ch, fp, i, False)[0] for ch in P.skel.charts)
            vm = sum(cell(ch, fm, i, False)[0] for ch in P.skel.charts)
            assert abs((vp - vm) / (2 * h) - W.get(int(j), 0.0)) < 1e-5, (i, j)
            checked += 1
    assert checked > 0
