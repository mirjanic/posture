"""Extracting the topological coefficients c_i from computed exponents.

Given f(alpha) at level k, put F = f/k and xi = alpha/k.  On a 1-dimensional
stratum of dSigma_{n-1} through a singular point of the affine structure the
local model is

    F(t) = c_0 + c_1 r^2 + c_2 r^2 log r,     r = |t - t_sing|,

and on a higher-dimensional stratum

    F(xi) = quadratic(xi) + sum_s (q_s/4) D_s log D_s,   D_s = dist(xi, Delta_s)^2,

whose transverse expansion reproduces q_s r^2 log r.  `fit_edge` offers two
modes, selected by its `baseline` parameter:

* `baseline=None` -- unconstrained (c_0, c_1, c_2).  Badly conditioned,
  because r^2 and r^2 log r are nearly parallel over the short range a
  lattice of spacing 1/k can resolve.
* `baseline=b` -- imposes the charge-independent baseline c_1 - c_2 = b,
  leaving one unknown charge q with c_1 = b + q, c_2 = q.  Much better
  conditioned and directly comparable to the topological prediction.
  `fit_edge_constrained` remains as a thin wrapper for this mode.

Each coefficient is then Richardson extrapolated in 1/k, since finite k is the
dominant systematic: the log is only resolved down to r ~ 1/k.
"""

from __future__ import annotations

from typing import TYPE_CHECKING, Any

import numpy as np

if TYPE_CHECKING:
    from ..solver.laguerre import LaguerreProblem

__all__ = [
    "BASELINE_C1",
    "coefficient_table",
    "fit_edge",
    "fit_edge_constrained",
    "fit_stratum",
    "richardson",
    "stratum_data",
]


# --------------------------------------------------------------------------
# extraction
# --------------------------------------------------------------------------


def stratum_data(P: LaguerreProblem, S: tuple[int, ...]) -> tuple[np.ndarray, np.ndarray]:
    """(xi, F) for the sites supported on the closed stratum spanned by {e_i, i in S}.

    xi is returned in the barycentric coordinates of that stratum, so a
    1-dimensional stratum gives xi of shape (m, 2) and t = xi[:, 0].
    """
    mask = P.skel.sites_on_stratum(S)
    xi = P.sites[mask][:, list(S)] / P.k
    F = P.f[mask] / P.k
    order = np.lexsort(xi.T[::-1])
    return xi[order], F[order]


# --------------------------------------------------------------------------
# fits
# --------------------------------------------------------------------------


def _lstsq(X, y):
    coef, *_ = np.linalg.lstsq(X, y, rcond=None)
    resid = y - X @ coef
    dof = max(len(y) - X.shape[1], 1)
    s2 = float(resid @ resid) / dof
    cov = s2 * np.linalg.pinv(X.T @ X)
    return coef, np.sqrt(np.abs(np.diag(cov))), float(np.sqrt((resid**2).mean()))


def fit_edge(
    t,
    F,
    t_sing: float = 0.5,
    baseline: float | None = None,
    drop_singular: bool = True,
) -> dict[str, Any]:
    """Fit the edge model F = c_0 + c_1 r^2 + c_2 r^2 log r, r = |t - t_sing|.

    With ``baseline=None`` (default) all three coefficients are free and the
    returned dict carries ``c0``, ``c1``, ``c2``.  With ``baseline=b`` the
    constraint c_1 - c_2 = b is imposed -- the smooth background the
    discriminant charge q deforms, so that c_1 = b + q and c_2 = q -- and the
    fit of F - b r^2 = c_0 + q (r^2 + r^2 log r) returns ``c0``, ``q`` and the
    reconstructed ``c1``, ``c2``.  Both modes also return ``sigma`` (per-key
    standard errors), ``rms`` and ``npts``.
    """
    t = np.asarray(t, float)
    F = np.asarray(F, float)
    r = t - t_sing
    m = np.abs(r) > 1e-12 if drop_singular else np.ones(len(t), bool)
    if baseline is None:
        X = np.column_stack([np.ones(m.sum()), r[m] ** 2, r[m] ** 2 * np.log(np.abs(r[m]))])
        coef, sig, rms = _lstsq(X, F[m])
        return dict(
            c0=coef[0],
            c1=coef[1],
            c2=coef[2],
            sigma=dict(c0=sig[0], c1=sig[1], c2=sig[2]),
            rms=rms,
            npts=int(m.sum()),
        )
    base = baseline * r[m] ** 2
    X = np.column_stack([np.ones(m.sum()), r[m] ** 2 + r[m] ** 2 * np.log(np.abs(r[m]))])
    coef, sig, rms = _lstsq(X, F[m] - base)
    q = coef[1]
    return dict(
        c0=coef[0],
        q=q,
        c1=baseline + q,
        c2=q,
        sigma=dict(c0=sig[0], q=sig[1]),
        rms=rms,
        npts=int(m.sum()),
    )


def fit_edge_constrained(t, F, t_sing: float = 0.5, baseline_c1: float = 0.5) -> dict[str, Any]:
    """Constrained edge fit: `fit_edge(..., baseline=baseline_c1)`."""
    return fit_edge(t, F, t_sing=t_sing, baseline=baseline_c1)


def fit_stratum(xi, F, locus, degree: int = 2) -> dict[str, Any]:
    """Fit a polynomial of the given degree plus sum_s (q_s/4) D_s log D_s.

    Returns the polynomial coefficients and one charge per component of the
    discriminant, so it also works when Delta is a curve (the quintic case).
    `locus` is any object with a ``squared_distance(xi)`` method returning one
    row of squared distances per discriminant component.
    """
    xi = np.atleast_2d(np.asarray(xi, float))
    F = np.asarray(F, float)
    cols, names = [np.ones(len(xi))], ["1"]
    dim = xi.shape[1]
    for i in range(dim):
        cols.append(xi[:, i])
        names.append(f"xi{i}")
    if degree >= 2:
        for i in range(dim):
            for j in range(i, dim):
                cols.append(xi[:, i] * xi[:, j])
                names.append(f"xi{i}xi{j}")
    D = locus.squared_distance(xi)
    for s in range(len(D)):
        Ds = np.where(D[s] <= 0, 1e-300, D[s])
        cols.append(Ds * np.log(Ds) / 4.0)
        names.append(f"q{s}")
    X = np.column_stack(cols)
    coef, sig, rms = _lstsq(X, F)
    nq = len(D)
    return dict(
        names=names,
        coef=coef,
        sigma=sig,
        rms=rms,
        charges=coef[len(coef) - nq :] if nq else np.zeros(0),
        charge_sigma=sig[len(coef) - nq :] if nq else np.zeros(0),
    )


# --------------------------------------------------------------------------
# extrapolation in k
# --------------------------------------------------------------------------


def richardson(ks, values, order: int = 2, weights=None) -> tuple[float, float]:
    """Fit c(k) = c_inf + a/k + b/k^2 + ... and return (c_inf, sigma)."""
    ks = np.asarray(ks, float)
    v = np.asarray(values, float)
    X = np.column_stack([ks ** (-p) for p in range(order + 1)])
    if weights is not None:
        w = np.sqrt(np.asarray(weights, float))
        coef, sig, _ = _lstsq(X * w[:, None], v * w)
    else:
        coef, sig, _ = _lstsq(X, v)
    return float(coef[0]), float(sig[0])


#: Charge-independent baseline b = c_1 - c_2 of the edge model, per family n.
#: The discriminant charge q deforms a smooth background potential, so
#: c_1 = b + q and c_2 = q with b the quadratic coefficient the edge would
#: carry if no singular point sat on it.  On the torus the continuum profile
#: is exactly F = (t - 1/2)^2, hence b = 1.  For the K3 and the quintic the
#: Riemann-flat potential |xi|^2/4 restricts to an edge of dSigma_{n-1} as
#: const + (1/2)(t - 1/2)^2, hence b = 1/2.
BASELINE_C1 = {3: 1.0, 4: 0.5, 5: 0.5}


def coefficient_table(
    problems: list[LaguerreProblem],
    stratum: tuple[int, ...] = (0, 1),
    t_sing: float = 0.5,
    baseline_c1: float | None = None,
    order: int = 2,
    kmin_fit: int | None = None,
) -> tuple[list[dict], dict]:
    """Build the c_i(k) table and its k -> infinity extrapolation.

    `problems` is a list of solved LaguerreProblem objects at increasing k.
    `stratum` is the 1-dimensional stratum to read the boundary condition off.
    Each row carries k, npts, residual, the unconstrained c0/c1/c2/rms and the
    constrained c0_con/q_con/rms_con; the extrapolation dict holds the
    Richardson limits of c0, c1, c2, c0_con, q_con plus kmin_fit and
    baseline_c1.
    """
    if baseline_c1 is None:
        baseline_c1 = BASELINE_C1.get(problems[0].n, 0.5) if problems else 0.5
    rows = []
    for P in problems:
        xi, F = stratum_data(P, stratum)
        t = xi[:, 0]
        if len(t) < 4:
            continue
        u = fit_edge(t, F, t_sing)
        c = fit_edge(t, F, t_sing, baseline=baseline_c1)
        rows.append(
            dict(
                k=P.k,
                npts=u["npts"],
                residual=P.residual,
                c0=u["c0"],
                c1=u["c1"],
                c2=u["c2"],
                rms=u["rms"],
                c0_con=c["c0"],
                q_con=c["q"],
                rms_con=c["rms"],
            )
        )
    if not rows:
        return rows, {}
    # small k is dominated by lattice artefacts; extrapolate on the tail only
    k0 = kmin_fit if kmin_fit is not None else max(int(rows[0]["k"]), int(rows[-1]["k"]) // 2)
    tail = [r for r in rows if int(r["k"]) >= k0] or rows
    ks = [r["k"] for r in tail]
    ext: dict[str, Any] = {"kmin_fit": k0, "baseline_c1": baseline_c1}
    for key in ("c0", "c1", "c2", "c0_con", "q_con"):
        if len(ks) > order + 1:
            ext[key] = richardson(ks, [r[key] for r in tail], order=order)
        else:
            ext[key] = (tail[-1][key], float("nan"))
    return rows, ext
