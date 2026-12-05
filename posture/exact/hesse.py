"""Level-two balanced matrices on the Hesse pencil, in closed form.

The Hesse pencil C_psi : z0^3 + z1^3 + z2^3 = 3 psi z0 z1 z2 is the Fermat case of
the family at n = 3, with tau = 1/(3 psi).  At level k = 2 all six quadrics are
allowed and form a basis of H^0(C_psi, O(2)).  Write the balanced metric for the
Calabi-Yau measure as the Kahler potential log sum_ab H_ab s_a conj(s_b).  It is
unique up to a positive scale and has three equal 2 x 2 blocks: the square z_i^2
pairs with z_j z_l ({i, j, l} = {0, 1, 2}), every other entry vanishes, and

    H[2e_i, 2e_i] = h_p,    H[e_j+e_l, e_j+e_l] = h_m,    H[2e_i, e_j+e_l] = h_o .

If K is the flat L^2 Gram matrix of (z0^2, z1 z2), then H = conj(K^-1) blockwise,
so up to the positive factor 1/det K

    (h_p, h_o, h_m) = (K_22, -conj(K_12), K_11) .

THE CLOSED FORM.  Let s be a root of s^3 - 3 psi s + 2 = 0: (s : 1 : 1) is the
point of C_psi to which the level-three theta map sends the origin.

* Real psi > 1.  s = 2 sqrt(psi) cos(arccos(-psi^{-3/2}) / 3) > 1 is the largest
  root, and K = [[s^2, 1], [1, s]], so h_p : h_o : h_m = s : -1 : s^2 and
  h_o h_m = -h_p^2.  Proved: the flat metric is balanced (Heisenberg + Schur),
  the Hesse group makes G = K (x) I_3, and the level-three product formula
  theta_a theta_b = sum_e A_{a-b+3e} theta_{6,a+b+3e} evaluated at zeta = 0 gives
  K = [[T0^2, T1^2], [T1^2, T0 T1]], T_j = theta_{3,j}(0), s = T0/T1.
* Real psi < 1.  s is the root with Im s > 0 and
  K = +-Re[sqrt(psi conj(s) - 1) [[s^2, 1], [1, s]]], with the sign that makes
  K positive.  This uses the identity F(0) + F(1/2) = 0 for
  F = theta_{3,1} (theta_{3,0}^3 - theta_{3,1}^3).  It follows from consistency
  of the product formula: at zeta = 0 and 1/2 it gives the six products of
  A0..A3, and (A0 A2)^2 = A0^2 A2^2, (A1 A3)^2 = A1^2 A3^2 force
  kappa^2 (1 - s'^3) = s^3 - 1.
* Every psi, no theta functions (`k2_gram_from_roots`, the default off the real
  line).  Take any two distinct roots s, t of the cubic and either kappa with
  kappa^2 = (1 - psi s) / (psi t - 1).  With P_+- = s +- kappa t and
  Q_+- = s^2 +- kappa t^2,
      h_p = |P_+| + |P_-|,   h_m = |Q_+| + |Q_-|,
      h_o = -(1 + conj kappa) P_+/|P_+| - (1 - conj kappa) P_-/|P_-| ,
  whichever roots, order and sign are taken.  Same proof.
* Every psi, with theta functions (method="theta").
  K = [[|A0|^2 + |A3|^2, A0 conj(A2) + A3 conj(A1)], [., |A1|^2 + |A2|^2]]
  with A_c = sum_l q^{3 (l + c/6)^2}, q = e^{2 pi i Om} and Om the modulus of
  C_psi.  It is evaluated in whichever of four frames sits deepest in its cusp:
  the z-frame (cusp psi = oo), or the Fourier frame L_j = sum_m w^{jm} z_m after
  the rotation z2 -> w^m z2 (cusp psi = w^m, w = e^{2 pi i/3}).  The Fourier
  transform maps C_psi onto C_psi' with psi' = (psi + 2)/(psi - 1) and gives
  9 z0^2 = S + 2P, 9 z1 z2 = S - P, where S = sum L_j^2 and P = sum_{i<j} L_i L_j.
  The two routes agree to the working precision (tests/test_hesse.py).

AT psi = 1 the member is a triangle of lines, as at psi = oo, and psi = 1 is
the large complex structure point of the Fourier frame with tau' ~ (psi - 1)/9.
So K -> [[1, 1], [1, 1]], H -> [[I, -I], [-I, I]] (rank three), and the entries
have a square-root cusp with no logarithm.  With h_m = 1:

    psi = 1 + eps^2 :  h_p = 1 - eps + 2/3 eps^2 - 5/18 eps^3 + ...   (`k2_puiseux`),
    psi = 1 - eps^2 :  h_p = 1 - eps + 2 eps^2 - 59/18 eps^3 + ...,
    complex psi     :  h_p = 1 - |psi - 1|^{1/2} + O(|psi - 1|).

LEVEL THREE (`k3_balanced_matrix`).  The diagonal tau and the cyclic shift commute on
cubics, and each of the nine characters of the group they generate occurs once, so
H is diagonal in the character sections v (`k3_characters`) and
e^phi = sum_v |v|^2 / ||v||^2 with

    ||v||^2 / ||xyz||^2 = prod_{c in S_v} |3 (psi - c)|^{2/3}    (`k3_norms`),

S_v being the finite singular members c in {1, w, w^2} at which v collapses.  This
holds for every psi, and is proved: log of each ratio is harmonic in psi (the norms
are |theta constant|^2 up to a common factor), the Fourier map L_j = sum_m w^{jm} z_m
and the rotation z2 -> w z2 bring every singular member to psi = oo, where leading
theta terms give the exponents, and Liouville does the rest.  The tests check it
against the T-map and the exact Tate-curve Gram, and pin the two linear maps of the
proof.

Donaldson's T-map evaluated by quadrature on `curve_points` (`tmap_residual`) is a
check independent of all of the above.
"""

from __future__ import annotations

from fractions import Fraction
from typing import Any

import mpmath
import numpy as np
from beartype import beartype
from jaxtyping import Complex, jaxtyped

__all__ = [
    "K2_SITES",
    "K3_MONOMIALS",
    "K3_SITES",
    "curve_points",
    "hesse_modulus",
    "hesse_parameter",
    "k2_balanced_matrix",
    "k2_block",
    "k2_gram",
    "k2_gram_from_roots",
    "k2_puiseux",
    "k2_root",
    "k3_balanced_matrix",
    "k3_characters",
    "k3_norms",
    "tmap_residual",
]

#: The mpmath context, typed Any: mpmath builds its attributes dynamically.
mp: Any = mpmath.mp

#: The level-two sites in the order of `posture.core.monomials.allowed_sites(3, 2)`.
K2_SITES: tuple[tuple[int, int, int], ...] = (
    (0, 0, 2),
    (0, 1, 1),
    (0, 2, 0),
    (1, 0, 1),
    (1, 1, 0),
    (2, 0, 0),
)

_W = np.exp(2j * np.pi / 3)
#: (z0, z1, z2) from the Fourier coordinates L_j = sum_m w^{jm} z_m.
_DFT_INV = np.array([[1, 1, 1], [1, _W**2, _W], [1, _W, _W**2]]) / 3
#: Guard digits carried inside every evaluation.
_GUARD = 20

#: The level-three allowed sites, in the order of `posture.core.monomials.allowed_sites(3, 3)`.
K3_SITES: tuple[tuple[int, int, int], ...] = (
    (0, 0, 3),
    (0, 1, 2),
    (0, 2, 1),
    (0, 3, 0),
    (1, 0, 2),
    (1, 2, 0),
    (2, 0, 1),
    (2, 1, 0),
    (3, 0, 0),
)
#: Every degree-three monomial, in the order of `posture.core.monomials.compositions(3, 3)`.
K3_MONOMIALS: tuple[tuple[int, int, int], ...] = (
    (0, 0, 3),
    (0, 1, 2),
    (0, 2, 1),
    (0, 3, 0),
    (1, 0, 2),
    (1, 1, 1),
    (1, 2, 0),
    (2, 0, 1),
    (2, 1, 0),
    (3, 0, 0),
)

#: (6, 6) complex matrix indexed by `K2_SITES`.
MatrixK2 = Complex[np.ndarray, "6 6"]
#: Square complex matrix.
MatrixC = Complex[np.ndarray, "m m"]
#: (m, 3) complex points of P^2.
PointsC = Complex[np.ndarray, "m 3"]


def _w() -> Any:
    """w = e^{2 pi i/3} at the working precision."""
    return mp.expjpi(mp.mpf(2) / 3)


def _real(psi: Any) -> Any:
    """psi as an mpf; a ValueError if it has an imaginary part."""
    p = mp.mpmathify(psi)
    if mp.im(p) != 0:
        raise ValueError(f"psi = {psi} is not real; use k2_gram for complex psi")
    return mp.re(p)


def _theta_terms(Om: Any) -> range:
    """Summation range making the theta series exact to the working precision."""
    if mp.im(Om) <= 0:
        raise ValueError(f"the modulus {Om} is not in the upper half plane")
    reach = (mp.dps + 10) * mp.log(10) / (6 * mp.pi * mp.im(Om))
    L = int(mp.sqrt(reach)) + 3
    return range(-L, L + 1)


def _theta3(j: int, Om: Any, zeta: Any = 0) -> Any:
    """theta_{3,j}(zeta) = sum_m q^{(3/2)(m + j/3)^2} e^{2 pi i (3m + j) zeta}, q = e^{2pi i Om}."""
    y = [m + mp.mpf(j) / 3 for m in _theta_terms(Om)]
    return mp.fsum(mp.exp(3j * mp.pi * Om * x * x + 6j * mp.pi * x * zeta) for x in y)


def _theta6(c: int, Om: Any) -> Any:
    """A_c = sum_l q^{3 (l + c/6)^2}, the constants of the level-three product formula."""
    y = [n + mp.mpf(c) / 6 for n in _theta_terms(Om)]
    return mp.fsum(mp.exp(6j * mp.pi * Om * x * x) for x in y)


def _psi_of(Om: Any) -> Any:
    a, b = _theta3(0, Om), _theta3(1, Om)
    return (a**3 + 2 * b**3) / (3 * a * b**2)


def _modulus(psi: Any) -> Any:
    guess = 3j / (2 * mp.pi) * mp.log(3 * psi)  # 3 psi ~ q^{-1/3} at the cusp
    # relative residual: findroot verifies |f|^2 against an absolute tolerance
    return mp.findroot(lambda o: _psi_of(o) / psi - 1, guess)


def hesse_parameter(Om: Any, dps: int = 30) -> Any:
    """Hesse parameter of the level-three theta image of C/(Z + Om Z).

    The image of zeta = 0 is (T0 : T1 : T1), T_j = theta_{3,j}(0), so

        psi = (T0^3 + 2 T1^3) / (3 T0 T1^2) .

    Near the cusp 3 psi = q^{-1/3} (1 + O(q)).

    Parameters
    ----------
    Om : complex or mpmath number
        Modulus in the upper half plane.
    dps : int
        Decimal digits of the result.

    Returns
    -------
    mpmath.mpc
    """
    with mp.workdps(dps + _GUARD):
        return _psi_of(mp.mpmathify(Om))


def hesse_modulus(psi: Any, dps: int = 30) -> Any:
    """A modulus Om with `hesse_parameter(Om) = psi`, continued from the cusp at infinity.

    Newton from Om = (3i / 2pi) log(3 psi).  This is reliable for |psi| >= 2, the
    range the frame choice of `k2_gram` and `curve_points` always feeds it.  For
    real psi > 1 it equals Om = (i/sqrt3) F(1 - psi^-3) / F(psi^-3) with
    F = 2F1(1/3, 2/3; 1; .).

    Parameters
    ----------
    psi : complex or mpmath number
    dps : int
        Decimal digits of the result.

    Returns
    -------
    mpmath.mpc
    """
    with mp.workdps(dps + _GUARD):
        return _modulus(mp.mpmathify(psi))


def k2_root(psi: Any, dps: int = 30) -> Any:
    """The root s of s^3 - 3 psi s + 2 = 0 that the theta map assigns to the origin.

    For real psi >= 1 it is the largest root,

        s = 2 sqrt(psi) cos(arccos(-psi^{-3/2}) / 3) >= 1 .

    For real psi < 1 it is the root with Im s > 0,
    s = (-r + i sqrt(3 r^2 - 12 psi)) / 2, where the real root
    r = -2 / (a^2 + a c + c^2), a = cbrt(D - 1), c = cbrt(D + 1),
    D = sqrt(1 - psi^3) is Cardano's formula without its cancellation.

    Parameters
    ----------
    psi : float or mpmath number
        Real Hesse parameter.
    dps : int
        Decimal digits of the result.

    Returns
    -------
    mpmath.mpf (psi >= 1) or mpmath.mpc (psi < 1)

    Raises
    ------
    ValueError
        If psi is not real.
    """
    with mp.workdps(dps + _GUARD):
        p = _real(psi)
        if p >= 1:
            return 2 * mp.sqrt(p) * mp.cos(mp.acos(-(p ** mp.mpf(-1.5))) / 3)
        D = mp.sqrt(1 - p**3)
        a = mp.sign(D - 1) * mp.cbrt(abs(D - 1))
        c = mp.cbrt(D + 1)
        r = -2 / (a * a + a * c + c * c)
        return mp.mpc(-r / 2, mp.sqrt(max(3 * r * r - 12 * p, 0)) / 2)


def _gram_theta(Om: Any) -> Any:
    """Gram of (z0^2, z1 z2) on the theta image of C/(Z + Om Z), up to a positive scale."""
    A = [_theta6(c, Om) for c in range(4)]
    k11 = abs(A[0]) ** 2 + abs(A[3]) ** 2
    k12 = A[0] * mp.conj(A[2]) + A[3] * mp.conj(A[1])
    k22 = abs(A[1]) ** 2 + abs(A[2]) ** 2
    return mp.matrix([[k11, k12], [mp.conj(k12), k22]])


def _frame(psi: Any) -> tuple[int | None, Any]:
    """The frame deepest in its cusp: (None, psi) or (m, psi'_m), psi'_m = inf at psi = w^m.

    Frame m is the Fourier frame after z2 -> w^m z2, which maps C_psi onto
    C_{w^-m psi}; its parameter is psi'_m = (w^-m psi + 2) / (w^-m psi - 1).
    """
    best: tuple[int | None, Any] = (None, psi)
    for m in range(3):
        pm = psi * _w() ** (-m)
        if abs(pm - 1) < mp.eps:
            return m, mp.inf
        pe = (pm + 2) / (pm - 1)
        if abs(pe) > abs(best[1]):
            best = (m, pe)
    return best


def _gram_theta_route(psi: Any) -> Any:
    """Gram block from the theta constants, in the frame chosen by `_frame`."""
    m, pe = _frame(psi)
    if m is None:
        return _gram_theta(_modulus(pe))
    Kp = mp.matrix([[1, 0], [0, 0]]) if pe == mp.inf else _gram_theta(_modulus(pe))
    B = mp.matrix([[1, 2], [1, -1]])
    K = B * Kp * B.T
    K[0, 1] *= _w() ** m
    K[1, 0] *= _w() ** (-m)
    return K


def _cubic_roots(psi: Any) -> list[Any]:
    """The roots of s^3 - 3 psi s + 2 = 0 by Cardano.

    s = w^k u + w^-k psi / u with u^3 = -1 +- sqrt(1 - psi^3); the sign makes |u^3|
    the larger of the two, so u never vanishes.
    """
    r = mp.sqrt(1 - psi**3)
    a = -1 + r if abs(-1 + r) >= abs(-1 - r) else -1 - r
    u = mp.cbrt(a)
    return [_w() ** k * u + _w() ** (-k) * psi / u for k in range(3)]


def _phase(z: Any) -> Any:
    """conj(z) / |z|, and 0 at z = 0 (its coefficient vanishes there too)."""
    return mp.conj(z) / abs(z) if z != 0 else mp.mpf(0)


def k2_gram_from_roots(s: Any, t: Any, kappa: Any) -> Any:
    """The Gram block of (z0^2, z1 z2) from two roots of the cubic, up to a positive scale.

    For any two distinct roots s, t of s^3 - 3 psi s + 2 = 0 and either kappa with
    kappa^2 = (1 - psi s) / (psi t - 1), put P_+- = s +- kappa t, Q_+- = s^2 +- kappa t^2:

        K_11 = |Q_+| + |Q_-|,   K_22 = |P_+| + |P_-|,
        K_12 = (1 + kappa) conj(P_+)/|P_+| + (1 - kappa) conj(P_-)/|P_-| ,

    so h_p = |P_+| + |P_-|, h_m = |Q_+| + |Q_-| and
    h_o = -(1 + conj kappa) P_+/|P_+| - (1 - conj kappa) P_-/|P_-|.

    (s : 1 : 1) and (t : 1 : 1) are the images of the 2-torsion points zeta = 0 and
    zeta = 1/2 under some theta map of C_psi.  There the level-three product formula
    gives A0^2 +- A3^2, A0 A2 +- A1 A3 and A2^2 +- A1^2 as the values of x^2, y^2 and
    xy, and the identity F(0) + F(1/2) = 0 (module docstring) fixes the relative
    scale kappa = theta_{3,1}(1/2)^2 / theta_{3,1}(0)^2.  Then |A_c|^2 = |A_c^2| and
    A0 conj(A2) = A0 A2 conj(A2^2) / |A2^2| give the formula.  It does not depend on
    the choice of roots, their order or the sign of kappa (tests/test_hesse.py).
    Evaluated at the current mpmath precision.

    Parameters
    ----------
    s, t : mpmath number
        Two distinct roots of the cubic.
    kappa : mpmath number
        A square root of (1 - psi s) / (psi t - 1).

    Returns
    -------
    mpmath.matrix
    """
    Pp, Pm = s + kappa * t, s - kappa * t
    k11 = abs(s**2 + kappa * t**2) + abs(s**2 - kappa * t**2)
    k22 = abs(Pp) + abs(Pm)
    k12 = (1 + kappa) * _phase(Pp) + (1 - kappa) * _phase(Pm)
    return mp.matrix([[k11, k12], [mp.conj(k12), k22]])


def _gram_two_roots(psi: Any) -> Any:
    """`k2_gram_from_roots` with a well-conditioned choice of roots.

    t maximises |psi t - 1| = |t^3 - 1| / 3, which keeps kappa bounded (even at the
    singular members, where kappa = 0 for the right pair); s then keeps P_+- away
    from zero.
    """
    roots = _cubic_roots(psi)
    t = max(roots, key=lambda r: abs(psi * r - 1))
    best: tuple[Any, Any, Any] | None = None
    for s in (r for r in roots if r is not t):
        kappa = mp.sqrt((1 - psi * s) / (psi * t - 1))
        score = min(abs(s + kappa * t), abs(s - kappa * t))
        if best is None or score > best[0]:
            best = (score, s, kappa)
    assert best is not None
    return k2_gram_from_roots(best[1], t, best[2])


def k2_gram(psi: Any, dps: int = 30, method: str = "algebraic") -> Any:
    """Flat L^2 Gram matrix of (z0^2, z1 z2) on C_psi, up to a positive scale.

    method = "algebraic" (default) uses no theta functions: the closed forms of the
    module docstring on the real line and `k2_gram_from_roots` off it.

    method = "theta" uses the level-six theta constants directly; the tests hold
    the two routes together.  They are evaluated in the frame chosen by `_frame` and transported
    back by 9 z0^2 = S + 2P, 9 z1 z2 = S - P and the rotation z2 -> w^m z2, which
    multiplies K_12 by w^m.  The singular members have the limit
    [[1, w^m], [w^-m, 1]] at psi = w^m.

    Parameters
    ----------
    psi : complex, float or mpmath number
    dps : int
        Decimal digits of the result.
    method : {"algebraic", "theta"}

    Returns
    -------
    mpmath.matrix
        Hermitian 2 x 2, positive definite unless psi^3 = 1.
    """
    if method not in ("algebraic", "theta"):
        raise ValueError(f"method must be 'algebraic' or 'theta', not {method!r}")
    with mp.workdps(dps + _GUARD):
        p = mp.mpmathify(psi)
        if method == "theta":
            return _gram_theta_route(p)
        if mp.im(p) == 0:
            p = mp.re(p)
            s = k2_root(p, dps)
            if p >= 1:
                return mp.matrix([[s**2, 1], [1, s]])
            c = mp.sqrt(p * mp.conj(s) - 1)
            K = mp.matrix([[mp.re(c * s**2), mp.re(c)], [mp.re(c), mp.re(c * s)]])
            return K if K[0, 0] > 0 else -K
        return _gram_two_roots(p)


def k2_block(psi: Any, dps: int = 30, method: str = "algebraic") -> tuple[Any, Any, Any]:
    """The three distinct entries (h_p, h_o, h_m), normalised by max(h_p, h_m) = 1.

    h_p sits on the squares z_i^2, h_m on the products z_j z_l, and h_o at
    (z_i^2, z_j z_l).  For real psi > 1 this is (1/s, -1/s^2, 1).

    Parameters
    ----------
    psi : complex, float or mpmath number
    dps : int
        Decimal digits of the result.
    method : {"algebraic", "theta"}
        See `k2_gram`.

    Returns
    -------
    tuple
        h_p and h_m as mpmath.mpf; h_o as mpmath.mpf for real psi, else mpmath.mpc.
    """
    with mp.workdps(dps + _GUARD):
        K = k2_gram(psi, dps, method)
        hp, hm = mp.re(K[1, 1]), mp.re(K[0, 0])
        ho = -mp.conj(K[0, 1])
        top = max(hp, hm)
        return hp / top, ho / top, hm / top


@jaxtyped(typechecker=beartype)
def k2_balanced_matrix(
    psi: complex | float | int, dps: int = 30, method: str = "algebraic"
) -> MatrixK2:
    """The level-two balanced matrix of C_psi, rows and columns in `K2_SITES` order.

    H[a, b] is the coefficient of s_a conj(s_b) in the Kahler potential, with the
    largest diagonal entry normalised to one (the gauge of `posture.exact.tate`).

    Parameters
    ----------
    psi : complex or float
        Hesse parameter, any value; at psi^3 = 1 the rank-three limit.
    dps : int
        Working precision of the evaluation.
    method : {"algebraic", "theta"}
        See `k2_gram`.

    Returns
    -------
    numpy.ndarray
        (6, 6) complex Hermitian.
    """
    hp, ho, hm = k2_block(psi, dps, method)
    h_p, h_m, h_o = float(hp), float(hm), complex(ho)
    index: dict[tuple[int, ...], int] = {a: r for r, a in enumerate(K2_SITES)}
    H = np.zeros((6, 6), dtype=np.complex128)
    for i in range(3):
        square = tuple(2 if t == i else 0 for t in range(3))
        product = tuple(0 if t == i else 1 for t in range(3))
        a, b = index[square], index[product]
        H[a, a], H[b, b] = h_p, h_m
        H[a, b], H[b, a] = h_o, h_o.conjugate()
    return H


def _series_mul(a: list[Fraction], b: list[Fraction]) -> list[Fraction]:
    N = len(a)
    out = [Fraction(0)] * N
    for i, x in enumerate(a):
        for j in range(N - i):
            out[i + j] += x * b[j]
    return out


def _series_inv(a: list[Fraction]) -> list[Fraction]:
    out = [1 / a[0]]
    for n in range(1, len(a)):
        out.append(-sum((a[k] * out[n - k] for k in range(1, n + 1)), Fraction(0)) / a[0])
    return out


def _series_sqrt(a: list[Fraction]) -> list[Fraction]:
    """Square root of a series with constant term one."""
    out = [Fraction(1)]
    for n in range(1, len(a)):
        cross = sum((out[k] * out[n - k] for k in range(1, n)), Fraction(0))
        out.append((a[n] - cross) / 2)
    return out


def k2_puiseux(order: int = 6) -> tuple[list[Fraction], list[Fraction]]:
    """Exact expansion at psi = 1 + eps^2 of h_p/h_m = 1/s and h_o/h_m = -1/s^2.

    With s = 1 + eps y the cubic becomes y^2 = 3 (1 + eps y) / (3 + eps y), y(0) = 1,
    which fixes y order by order.

    Parameters
    ----------
    order : int
        Highest power of eps returned.

    Returns
    -------
    (list of Fraction, list of Fraction)
        Coefficients of eps^0, ..., eps^order: 1, -1, 2/3, -5/18, ... for h_p/h_m.
    """
    N = order + 1
    one = [Fraction(1)] + [Fraction(0)] * order
    y = list(one)
    for _ in range(N):
        ey = [Fraction(0), *y[:order]]
        num = [u + v for u, v in zip(one, ey, strict=True)]
        den = [u + v / 3 for u, v in zip(one, ey, strict=True)]
        y = _series_sqrt(_series_mul(num, _series_inv(den)))
    s = [u + v for u, v in zip(one, [Fraction(0), *y[:order]], strict=True)]
    hp = _series_inv(s)
    return hp, [-c for c in _series_mul(hp, hp)]


def k3_characters() -> list[tuple[str, dict[tuple[int, int, int], Any], tuple[Any, ...]]]:
    """The nine Hesse characters at level three, at the current mpmath precision.

    The diagonal tau = diag(1, w, w^2) and the cyclic shift commute on cubics, and each
    character of the group they generate occurs once in H^0(C_psi, O(3)).  So the
    flat Gram matrix, and with it H, is diagonal in these sections.  Each entry is
    (name, {monomial: coefficient}, S), where S is the set of finite singular members
    psi = c in {1, w, w^2} at which the section collapses (see `k3_norms`).  On the
    curve xyz = (x^3 + y^3 + z^3) / (3 psi).

    Returns
    -------
    list of (str, dict, tuple)
    """
    W = _w()
    W2 = W**2
    one = mp.mpf(1)
    return [
        ("xyz", {(1, 1, 1): one}, ()),
        ("A1 = x^3 + w y^3 + w^2 z^3", {(3, 0, 0): one, (0, 3, 0): W, (0, 0, 3): W2}, (one, W, W2)),
        ("A2 = x^3 + w^2 y^3 + w z^3", {(3, 0, 0): one, (0, 3, 0): W2, (0, 0, 3): W}, (one, W, W2)),
        ("B1 = x^2 y + y^2 z + z^2 x", {(2, 1, 0): one, (0, 2, 1): one, (1, 0, 2): one}, (W, W2)),
        (
            "C11 = x^2 y + w y^2 z + w^2 z^2 x",
            {(2, 1, 0): one, (0, 2, 1): W, (1, 0, 2): W2},
            (one, W2),
        ),
        (
            "C12 = x^2 y + w^2 y^2 z + w z^2 x",
            {(2, 1, 0): one, (0, 2, 1): W2, (1, 0, 2): W},
            (one, W),
        ),
        ("B2 = x^2 z + y^2 x + z^2 y", {(2, 0, 1): one, (1, 2, 0): one, (0, 1, 2): one}, (W, W2)),
        (
            "C21 = x^2 z + w y^2 x + w^2 z^2 y",
            {(2, 0, 1): one, (1, 2, 0): W, (0, 1, 2): W2},
            (one, W),
        ),
        (
            "C22 = x^2 z + w^2 y^2 x + w z^2 y",
            {(2, 0, 1): one, (1, 2, 0): W2, (0, 1, 2): W},
            (one, W2),
        ),
    ]


def k3_norms(psi: Any, dps: int = 30) -> list[Any]:
    """Flat norms of the level-three characters relative to xyz, for every psi.

        ||v||^2 / ||xyz||^2 = prod_{c in S_v} |3 (psi - c)|^{2/3} ,

    with S_v from `k3_characters`; the proof is sketched in the module docstring.  It
    agrees with Donaldson's T-map to 1e-14 at real and complex psi, and with the exact
    theta-basis Gram to 1e-40 (tests/test_hesse.py, scripts/exact/hesse_higher_k.py).

    Parameters
    ----------
    psi : complex, float or mpmath number
    dps : int
        Decimal digits of the result.

    Returns
    -------
    list of mpmath.mpf
        In `k3_characters` order.
    """
    with mp.workdps(dps + _GUARD):
        p = mp.mpmathify(psi)
        third = mp.mpf(2) / 3
        return [mp.fprod(abs(3 * (p - c)) ** third for c in S) for _, _, S in k3_characters()]


def _k3_decomposition(psi: Any) -> Any:
    """d with z^alpha = sum_chi d[alpha, chi] v_chi on C_psi, rows in `K3_MONOMIALS` order.

    The nine characters and the cubic x^3 + y^3 + z^3 - 3 psi xyz are a basis of the
    cubic forms for every psi; restricting to the curve drops the cubic.
    """
    chars = k3_characters()
    basis = mp.matrix(10, 10)
    for j, (_, coeffs, _) in enumerate(chars):
        for a, c in coeffs.items():
            basis[K3_MONOMIALS.index(a), j] = c
    for a, c in (((3, 0, 0), 1), ((0, 3, 0), 1), ((0, 0, 3), 1), ((1, 1, 1), -3 * psi)):
        basis[K3_MONOMIALS.index(a), 9] = c
    inv = basis**-1  # column alpha of inv: coordinates of z^alpha in (characters, cubic)
    return mp.matrix([[inv[j, i] for j in range(9)] for i in range(10)])


@jaxtyped(typechecker=beartype)
def k3_balanced_matrix(
    psi: complex | float | int, dps: int = 30, basis: str = "allowed"
) -> MatrixC:
    """The level-three balanced matrix of C_psi, largest diagonal entry one.

    H is diagonal in the characters, so the potential is
    e^phi = sum_v |v|^2 / ||v||^2 with the norms of `k3_norms`.

    basis = "allowed" (default): rows and columns in `K3_SITES` order, the basis of
    the cymyc runs.  H_ab = sum_v e_va conj(e_vb) / ||v||^2, where e_v is v in the
    allowed monomials and xyz = (x^3 + y^3 + z^3) / (3 psi).  The allowed monomials
    stop being a basis at the Fermat point psi = 0, which is refused; near it they
    are ill-conditioned, and basis="ambient" is the one to use.

    basis = "ambient": rows and columns in `K3_MONOMIALS` order.  It is the
    pseudo-inverse convention of `posture.exact.tate`, H = conj(G^+) for the singular
    10 x 10 Gram matrix G = d N d^dagger of all monomials (d from the character
    decomposition, N the norms), so G^+ = (d^+)^dagger N^-1 d^+.  Valid at every psi.

    Parameters
    ----------
    psi : complex or float
    dps : int
        Working precision of the evaluation.
    basis : {"allowed", "ambient"}

    Returns
    -------
    numpy.ndarray
        (9, 9) or (10, 10) complex Hermitian.
    """
    if basis not in ("allowed", "ambient"):
        raise ValueError(f"basis must be 'allowed' or 'ambient', not {basis!r}")
    with mp.workdps(dps + _GUARD):
        p = mp.mpmathify(psi)
        chars = k3_characters()
        norms = k3_norms(p, dps)
        if basis == "allowed":
            if p == 0:
                raise ValueError("the allowed monomials are not a basis of H^0(O(3)) at psi = 0")
            H = mp.matrix(9, 9)
            for (name, coeffs, _), n in zip(chars, norms, strict=True):
                e = mp.matrix(9, 1)
                if name == "xyz":
                    for a in ((3, 0, 0), (0, 3, 0), (0, 0, 3)):
                        e[K3_SITES.index(a)] = 1 / (3 * p)
                else:
                    for a, c in coeffs.items():
                        e[K3_SITES.index(a)] = c
                H += e * e.H / n
        else:
            d = _k3_decomposition(p)
            d_plus = (d.H * d) ** -1 * d.H
            N_inv = mp.diag([1 / n for n in norms])
            H = (d_plus.H * N_inv * d_plus).apply(mp.conj)
        top = max(mp.re(H[i, i]) for i in range(H.rows))
        out = np.array([[complex(H[i, j] / top) for j in range(H.cols)] for i in range(H.rows)])
    return out.astype(np.complex128)


@jaxtyped(typechecker=beartype)
def curve_points(psi: complex | float | int, n: int = 96) -> PointsC:
    """Haar-uniform quadrature nodes on C_psi, one per cell of an n x n period grid.

    The level-three theta map of the frame chosen by `k2_gram` is evaluated at
    u = a + b Om, a, b in (Z + 1/2)/n, and pulled back to C_psi by the inverse
    Fourier transform and z2 -> w^-m z2.  The common Gaussian factor
    exp(-3 pi Im(Om) b^2) is divided out before summing, and each node is rescaled
    to max |z_j| = 1.  For an integrand homogeneous of degree zero, the mean over
    the nodes is the trapezoid rule for the Calabi-Yau integral, which converges
    exponentially in n.

    Parameters
    ----------
    psi : complex or float
        A smooth member (psi^3 != 1).
    n : int
        Grid size per period.

    Returns
    -------
    numpy.ndarray
        (n^2, 3) complex points.
    """
    with mp.workdps(30):
        m, pe = _frame(mp.mpmathify(psi))
        if pe == mp.inf:
            raise ValueError(f"psi = {psi} is a singular member of the pencil")
        Om = complex(_modulus(pe))
    a = (np.arange(n) + 0.5) / n
    A, B = np.meshgrid(a, a, indexing="ij")
    u, b = (A + B * Om).ravel(), B.ravel()
    M = int(np.ceil(np.sqrt(40 / (3 * np.pi * Om.imag)))) + 2
    shifts = np.arange(-M, M + 1)
    Z = np.empty((u.size, 3), dtype=np.complex128)
    for j in range(3):
        y = shifts + j / 3
        e = (
            3j * np.pi * Om * y**2
            + 6j * np.pi * np.multiply.outer(u, y)
            - 3 * np.pi * Om.imag * (b**2)[:, None]
        )
        Z[:, j] = np.exp(e).sum(-1)
    if m is not None:
        Z = Z @ _DFT_INV.T
        Z[:, 2] *= _W ** (-m)
    return Z / np.abs(Z).max(-1, keepdims=True)


@jaxtyped(typechecker=beartype)
def tmap_residual(
    psi: complex | float | int,
    H: MatrixC,
    n: int = 96,
    sites: tuple[tuple[int, int, int], ...] = K2_SITES,
) -> float:
    """Relative defect of Donaldson's T-map at H on C_psi, by quadrature.

    H is balanced iff

        T(H)_ab = int s_a conj(s_b) / (s^T H conj(s)) dmu = (H^T)^-1 / N .

    The return is max |T - c (H^T)^-1| / max |c (H^T)^-1|, with c matching the
    traces.  The balanced metric is unique, so a vanishing residual identifies H.

    Parameters
    ----------
    psi : complex or float
        A smooth member of the pencil.
    H : numpy.ndarray
        Hermitian positive definite, indexed by `sites`.
    n : int
        Grid size of `curve_points`.
    sites : tuple of monomials
        A basis of H^0(C_psi, O(k)): `K2_SITES` (default) or `K3_SITES`.

    Returns
    -------
    float
    """
    Z = curve_points(psi, n)
    S = np.stack([Z[:, 0] ** a[0] * Z[:, 1] ** a[1] * Z[:, 2] ** a[2] for a in sites], -1)
    den = np.einsum("pa,ab,pb->p", S, H, S.conj()).real
    T = np.einsum("pa,pb->ab", S, S.conj() / den[:, None]) / len(S)
    G = np.linalg.inv(H.T)
    c = np.trace(T) / np.trace(G)
    return float(np.abs(T - c * G).max() / np.abs(c * G).max())
