"""Diagnostics for the continuum limit of the equal-volume problem.

As k grows the sites alpha/k fill B, and the level-k problem converges to an
optimal-transport problem carrying B to itself under the cost c(y,xi) = 2 xi.y.
Three consequences of that limit are checkable at finite k, and this module
checks them.

The first is the facet rule: a point in the interior of the facet {y_j = 0} is
never owned by a site lying on that same facet. This is what forces the pairing
between the chart of y and the chart of its image to be unimodular, hence
det Hess F = 2^d rather than 2^d (d+1). It holds identically at every k -- the
`same_facet` column below is exactly zero -- and the proof is a transposition of
coordinates j and i, which fixes f by S_n-symmetry and strictly lowers the
objective.

The second is self-duality: in the limit the cost is symmetric and both
marginals are the uniform measure on B, so the problem is invariant under
exchanging them and the potential and its c-transform sum to a constant,
F + F^c = c_0, with c_0 the common value of F at the vertices.  This is not
Legendre self-duality -- for the bilinear cost F^c(y) = -F*(-2y), so the
relation reads F(y) - F*(-2y) = c_0, and the limit is not a quadratic.  On the
torus it holds to machine precision at every k, because there F is exactly the
quadratic (u - 1/2)^2 modulo the gauge; above it, it holds only in the limit and
the spread measures the distance to it.

The third is that the induced map is an involution exchanging each facet
barycentre with the opposite vertex.

Columns
    n, k              family and level
    residual          equal-volume residual of the solve
    same_facet        area owned in facet j by sites with alpha_j = 0 (zero)
    interior_frac     fraction of B whose owner lies in one facet's interior
    share_min/max     per-image-facet share of a facet's area (-> 1/(n-1))
    duality_spread    max - min of F + F^c over the sites (-> 0)
    c0                mean of F + F^c
    f_vertex          F at a vertex of B, predicted to equal c0
    involution        fraction of sites with T(T(alpha)) = alpha
"""

from __future__ import annotations

import argparse
import os

import numpy as np

from ..core.cells import laguerre_cell
from ..solver.laguerre import LaguerreProblem

__all__ = ["facet_images", "self_duality", "transport_row"]


def _cell(P: LaguerreProblem, chart, f: np.ndarray, i: int) -> tuple[float, float, dict | None]:
    """Cell of site i on `chart` through the public geometry backend.

    Thin wrapper over `posture.core.cells.laguerre_cell` with this problem's
    backends and rank cache.
    """
    return laguerre_cell(
        chart,
        f,
        i,
        False,
        backend=P.backend,
        ranks=P.rank_cache,
        facet_backend=P.facet_backend,
    )


def facet_images(P: LaguerreProblem) -> dict:
    """Decompose each facet's area by where its owning sites lie.

    Returns the total area that would violate the facet rule, the fraction of
    B owned by sites interior to a single facet, and the spread of the
    per-image-facet shares.

    Every site is a potential cell owner here, so `ensure_ranks(range(N))`
    builds the by-distance ordering seen from all N sites -- O(N^2) rank
    tables per chart.  That quadratic cost is intrinsic to the diagnostic
    (unlike the solver, which only ever evaluates orbit representatives).
    """
    P.ensure_ranks(range(P.N))
    f = P.theta[P.grp]
    same = 0.0
    interior = 0.0
    total = 0.0
    share: dict[tuple[int, int], float] = {}

    for chart in P.skel.charts:
        # facet_labels lists the surviving barycentric coordinates, so the one
        # missing from the label indexes the facet {y_j = 0}
        j = next(x for x in range(P.n) if x not in chart.label)
        for i in range(P.N):
            v, _, _ = _cell(P, chart, f, i)
            if v <= 1e-14:
                continue
            total += v
            if P.sites[i][j] == 0:
                same += v
            zeros = np.flatnonzero(P.sites[i] == 0)
            if len(zeros) == 1:
                interior += v
                key = (j, int(zeros[0]))
                share[key] = share.get(key, 0.0) + v

    vals = sorted(share.values())
    return dict(
        same_facet=same,
        interior_frac=interior / total if total else float("nan"),
        share_min=vals[0] if vals else float("nan"),
        share_max=vals[-1] if vals else float("nan"),
    )


def self_duality(P: LaguerreProblem) -> dict:
    """Test F + G = c_0 and the involution, both evaluated at the sites."""
    f = P.theta[P.grp]
    S = P.sites.astype(float)
    # G(beta/k) = min_alpha ( 2 (alpha/k).(beta/k) + f_alpha/k ), so k*(F+G)
    # is the row minimum of this matrix added to f
    obj = 2.0 * (S @ S.T) / P.k + f[None, :]
    env = obj.min(axis=1)
    arg = obj.argmin(axis=1)
    tot = (f + env) / P.k

    vertex = int(np.argmax(S.max(axis=1)))
    return dict(
        duality_spread=float(tot.max() - tot.min()),
        c0=float(tot.mean()),
        f_vertex=float(f[vertex] / P.k),
        involution=float(np.mean(arg[arg] == np.arange(P.N))),
    )


def transport_row(n: int, k: int, tol: float = 1e-10) -> dict:
    """Solve level (n, k) and evaluate every continuum diagnostic on it."""
    P = LaguerreProblem(n, k).solve(tol=tol)
    row = dict(n=n, k=k, residual=float(P.residual))
    row.update(facet_images(P))
    row.update(self_duality(P))
    return row


def main(argv=None) -> None:
    ap = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    ap.add_argument("--n", type=int, required=True)
    ap.add_argument("--kmin", type=int, default=2)
    ap.add_argument("--kmax", type=int, required=True)
    ap.add_argument("--out", default=None, help="directory for the CSV")
    a = ap.parse_args(argv)

    rows = []
    for k in range(a.kmin, a.kmax + 1):
        row = transport_row(a.n, k)
        rows.append(row)
        print(
            f"n={row['n']} k={row['k']:3d}  same_facet={row['same_facet']:.3e}"
            f"  interior={row['interior_frac']:.4f}"
            f"  duality={row['duality_spread']:.3e}"
            f"  c0={row['c0']:.6f}  involution={row['involution']:.3f}"
        )

    if a.out:
        try:
            import pandas as pd
        except ImportError as exc:
            raise ImportError(
                "writing the transport table needs pandas: "
                "install the 'tables' extra (uv sync --extra tables)"
            ) from exc

        os.makedirs(a.out, exist_ok=True)
        path = os.path.join(a.out, f"transport_n{a.n}_k{a.kmin}_{a.kmax}.csv")
        pd.DataFrame(rows).to_csv(path, index=False)
        print(f"wrote {path}")


if __name__ == "__main__":
    main()
