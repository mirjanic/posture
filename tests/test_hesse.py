"""The level-two and level-three Hesse closed forms, against independent ground truths.

The checks that do not share code with the closed forms: Donaldson's T-map by
quadrature on the curve, the Tate-curve Gram matrix of `posture.exact.tate`, the
hypergeometric modulus, and the agreement of the real closed forms with the
complex theta-constant route across the real axis.  At level three the two linear
maps of the proof (see `posture.exact.hesse`) are pinned as well.
"""

from fractions import Fraction
from typing import Any

import mpmath
import numpy as np
import pytest

from posture.core.monomials import allowed_sites
from posture.exact import hesse

W = complex(np.exp(2j * np.pi / 3))
mp: Any = mpmath.mp  # mpmath builds the context attributes dynamically


def test_sites_follow_the_package_order():
    assert tuple(tuple(int(x) for x in a) for a in allowed_sites(3, 2)) == hesse.K2_SITES


@pytest.mark.parametrize(
    "psi", ["1", "1.0001", "1.5", "7", "1e9", "0.9999", "0.5", "0", "-2", "-1e6"]
)
def test_root_solves_the_cubic(psi):
    """(s : 1 : 1) lies on C_psi: s^3 - 3 psi s + 2 = 0, s >= 1 above psi = 1, Im s > 0 below."""
    with mp.workdps(40):
        p = mp.mpf(psi)
        s = hesse.k2_root(p, 30)
        assert abs(s**3 - 3 * p * s + 2) < mp.mpf(10) ** -25 * max(1, abs(p) ** 1.5)
        if p >= 1:
            assert mp.im(s) == 0
            assert s >= 1
        else:
            assert mp.im(s) > 0


@pytest.mark.parametrize("psi", ["1.01", "2", "40"])
def test_root_is_the_theta_null_ratio(psi):
    """s = theta_{3,0}(0) / theta_{3,1}(0) at the modulus of C_psi (psi > 1)."""
    with mp.workdps(40):
        Om = hesse.hesse_modulus(mp.mpf(psi), 30)
        q = mp.exp(2j * mp.pi * Om)
        T0 = mp.fsum(q ** (mp.mpf(3) / 2 * m**2) for m in range(-30, 31))
        T1 = mp.fsum(q ** (mp.mpf(3) / 2 * (m + mp.mpf(1) / 3) ** 2) for m in range(-30, 31))
        assert abs(T0 / T1 - hesse.k2_root(mp.mpf(psi), 30)) < mp.mpf(10) ** -25


@pytest.mark.parametrize("psi", ["1.05", "1.5", "3", "40"])
def test_modulus_is_the_hypergeometric_period_ratio(psi):
    """Om = (i / sqrt 3) F(1 - psi^-3) / F(psi^-3), F = 2F1(1/3, 2/3; 1; .)."""
    with mp.workdps(40):
        p = mp.mpf(psi)
        F = lambda z: mp.hyp2f1(mp.mpf(1) / 3, mp.mpf(2) / 3, 1, z)  # noqa: E731
        expected = 1j / mp.sqrt(3) * F(1 - p**-3) / F(p**-3)
        assert abs(hesse.hesse_modulus(p, 30) - expected) < mp.mpf(10) ** -25


@pytest.mark.parametrize(
    "psi",
    [1.0001, 1.0723, 3.0, 1e6, 0.99, 0.0, -2.0, -50.0, 1 + 0.01j, 2 + 3j, 0.3 + 0.8j,
     W + 0.02, W * W - 0.01j, 1.5 * W, -2 * W],
)  # fmt: skip
def test_balanced_by_tmap_quadrature(psi):
    """T(H) = (H^T)^-1 / N to quadrature accuracy, in every frame of the module."""
    n = 128 if abs(psi - 1) < 0.01 else 96
    assert hesse.tmap_residual(psi, hesse.k2_balanced_matrix(psi), n) < 1e-12


@pytest.mark.parametrize("psi", [1.0001, 0.5, -3.0, 2 + 3j, W + 0.02, W * W - 0.01j])
def test_curve_points_lie_on_the_curve(psi):
    x, y, z = hesse.curve_points(psi, 32).T
    assert np.abs(x**3 + y**3 + z**3 - 3 * psi * x * y * z).max() < 1e-12


@pytest.mark.parametrize("psi", ["1.0001", "1.3", "6", "0.9999", "0.4", "-1", "-7"])
def test_real_closed_forms_continue_the_two_root_formula(psi):
    """psi + i eta (two roots) -> psi (real closed form) as eta -> 0, on both sides of 1."""
    with mp.workdps(40):
        exact = hesse.k2_block(mp.mpf(psi), 30)
        nearby = hesse.k2_block(mp.mpc(psi, "1e-24"), 30)
        assert all(abs(a - b) < mp.mpf(10) ** -20 for a, b in zip(exact, nearby, strict=True))


@pytest.mark.parametrize(
    "psi",
    ["1.0001", "1.3", "6", "0.9999", "0.4", "-1", "-7", "2+3j", "0.3+0.8j", "1+0.01j",
     "-3-4j", "0+1e-12j", "-0.5+0.866026j", "-0.5-0.866026j"],
)  # fmt: skip
def test_algebraic_route_is_the_theta_route(psi):
    """No theta functions (closed forms, two roots) against the level-six theta constants."""
    with mp.workdps(40):
        p = mp.mpmathify(complex(psi)) if "j" in psi else mp.mpf(psi)
        algebraic = hesse.k2_block(p, 30)
        theta = hesse.k2_block(p, 30, method="theta")
        assert all(abs(a - b) < mp.mpf(10) ** -25 for a, b in zip(algebraic, theta, strict=True))


@pytest.mark.parametrize("psi", ["2+3j", "0.3+0.8j", "-3-4j", "0.999-0.002j", "0.5", "1.7"])
def test_two_root_formula_does_not_depend_on_the_choice(psi):
    """Every ordered pair of distinct roots and both signs of kappa give the same H."""
    import itertools

    with mp.workdps(40):
        p = mp.mpmathify(complex(psi)) if "j" in psi else mp.mpf(psi)
        hp, ho, hm = hesse.k2_block(p, 30, method="theta")
        roots = mp.polyroots([1, 0, -3 * p, 2], extraprec=200)
        for s, t in itertools.permutations(roots, 2):
            for sign in (1, -1):
                kappa = sign * mp.sqrt((1 - p * s) / (p * t - 1))
                K = hesse.k2_gram_from_roots(s, t, kappa)
                assert abs(mp.re(K[1, 1]) / mp.re(K[0, 0]) - hp / hm) < mp.mpf(10) ** -25
                assert abs(-mp.conj(K[0, 1]) / mp.re(K[0, 0]) - ho / hm) < mp.mpf(10) ** -25


@pytest.mark.parametrize("psi", [2 + 3j, 0.3 + 0.8j, W + 0.02])
def test_theta_route_is_balanced(psi):
    assert hesse.tmap_residual(psi, hesse.k2_balanced_matrix(psi, method="theta")) < 1e-12


def test_unknown_method_is_refused():
    with pytest.raises(ValueError, match="method"):
        hesse.k2_gram(1.5, method="sympy")


@pytest.mark.parametrize("T", [1.5, 3.0, 6.0])
def test_tate_gram_is_the_closed_form(T):
    """The Tate-curve Gram matrix of `posture.exact.tate`, inverted, at q = e^-T (psi > 1)."""
    from posture.exact.tate import gram

    with mp.workdps(40):
        G = gram(2, mp.mpf(T), list(hesse.K2_SITES), mp, mp.mpf(10) ** -45)
        H = G**-1
        psi = mp.re(hesse.hesse_parameter(1j * mp.mpf(T) / (2 * mp.pi), 30))
        hp, ho, hm = hesse.k2_block(psi, 30)
        i: dict[tuple[int, ...], int] = {a: r for r, a in enumerate(hesse.K2_SITES)}
        sq, pr = i[(2, 0, 0)], i[(0, 1, 1)]
        assert abs(H[sq, sq] / H[pr, pr] - hp / hm) < mp.mpf(10) ** -20
        assert abs(H[sq, pr] / H[pr, pr] - ho / hm) < mp.mpf(10) ** -20


def test_special_values():
    """psi = 0 (extra Z_3), its Fourier image psi = -2, and the singular members psi^3 = 1.

    w and w^2 are only representable to the 40 digits used here, which leaves
    them 1e-40 from the cusp and the block |psi - w|^{1/2} ~ 1e-20 from its limit.
    """
    with mp.workdps(40):
        c = mp.cbrt(mp.mpf(1) / 2)
        for psi, expected, tol in [
            (0, (c, 0, 1), 25),
            (-2, ((1 + c) / (1 + 4 * c), (2 * c - 1) / (1 + 4 * c), 1), 25),
            (1, (1, -1, 1), 25),
            (mp.expjpi(mp.mpf(2) / 3), (1, -mp.expjpi(-mp.mpf(2) / 3), 1), 18),
            (mp.expjpi(mp.mpf(4) / 3), (1, -mp.expjpi(-mp.mpf(4) / 3), 1), 18),
        ]:
            got = hesse.k2_block(psi, 30)
            assert all(
                abs(a - b) < mp.mpf(10) ** -tol for a, b in zip(got, expected, strict=True)
            ), (psi, got)


def test_large_complex_structure_limit():
    """h_p = |tau|^{1/2} (1 + |tau|^{3/2} + ...), h_o = -tau (1 + 2 tau^{3/2} + ...): unit prefactors."""
    with mp.workdps(40):
        for psi in (mp.mpf(10) ** 6, mp.mpf(10) ** 12):
            tau = 1 / (3 * psi)
            hp, ho, hm = hesse.k2_block(psi, 30)
            assert hm == 1
            assert abs(hp / mp.sqrt(tau) - 1 - tau**1.5) < 10 * tau**3
            assert abs(ho / tau + 1 + 2 * tau**1.5) < 10 * tau**3


@pytest.mark.parametrize("psi", ["1.000001", "1.2", "10", "1e8"])
def test_off_diagonal_is_minus_the_square_above_one(psi):
    with mp.workdps(40):
        hp, ho, hm = hesse.k2_block(mp.mpf(psi), 30)
        assert abs(ho * hm + hp**2) < mp.mpf(10) ** -25


def test_puiseux_coefficients_at_psi_one():
    hp, ho = hesse.k2_puiseux(6)
    F = Fraction
    assert hp == [F(1), F(-1), F(2, 3), F(-5, 18), F(1, 27), F(7, 216), F(-4, 243)]
    assert ho == [F(-1), F(2), F(-7, 3), F(17, 9), F(-29, 27), F(41, 108), F(-7, 243)]
    with mp.workdps(40):
        eps = mp.mpf(10) ** -3
        got = hesse.k2_block(1 + eps**2, 30)
        for series, value in ((hp, got[0]), (ho, got[1])):
            approx = mp.fsum(
                mp.mpf(c.numerator) / c.denominator * eps**j for j, c in enumerate(series)
            )
            assert abs(approx - value) < eps**7


def test_cusp_from_below_and_in_every_direction():
    """h_p = 1 - |psi - 1|^{1/2} + ..., the coefficient 1 from every direction; psi < 1 series."""
    with mp.workdps(40):
        d = mp.mpf(10) ** -12
        for deg in (0, 60, 90, 180, 270):
            hp, _, _ = hesse.k2_block(1 + d * mp.expjpi(mp.mpf(deg) / 180), 30)
            assert abs((1 - hp) / mp.sqrt(d) - 1) < 1e-5
        eps = mp.mpf(10) ** -3
        hp, ho, _ = hesse.k2_block(1 - eps**2, 30)
        below_p = [1, -1, 2, mp.mpf(-59) / 18, mp.mpf(17) / 3]
        below_o = [-1, 2, -3, mp.mpf(47) / 9, mp.mpf(-79) / 9]
        assert abs(mp.polyval(below_p[::-1], eps) - hp) < 20 * eps**5
        assert abs(mp.polyval(below_o[::-1], eps) - ho) < 30 * eps**5


@pytest.mark.parametrize("psi", ["1.3", "0.4", "-5", "2+1j"])
def test_rotation_covariance(psi):
    """z2 -> w z2 maps C_psi onto C_{w^-1 psi}: h_p, h_m fixed and h_o(w psi) = w^-1 h_o(psi)."""
    with mp.workdps(40):
        p = mp.mpmathify(complex(psi)) if "j" in psi else mp.mpf(psi)
        w = mp.expjpi(mp.mpf(2) / 3)
        a, b = hesse.k2_block(p, 30), hesse.k2_block(w * p, 30)
        assert abs(a[0] - b[0]) < mp.mpf(10) ** -20
        assert abs(a[2] - b[2]) < mp.mpf(10) ** -20
        assert abs(b[1] - a[1] / w) < mp.mpf(10) ** -20


@pytest.mark.parametrize("psi", [1.0, 1.0723, 0.3, 2 + 3j, W])
def test_matrix_structure(psi):
    """Hermitian, the three pairs only, max diagonal one, rank six off psi^3 = 1 and three on it.

    In double precision W is 1e-16 from the cusp w, so three eigenvalues are ~1e-8, not zero.
    """
    H = hesse.k2_balanced_matrix(psi)
    assert np.allclose(H, H.conj().T, atol=1e-15)
    assert np.isclose(np.abs(np.diag(H)).max(), 1.0)
    i: dict[tuple[int, ...], int] = {a: r for r, a in enumerate(hesse.K2_SITES)}
    support = {(i[a], i[a]) for a in hesse.K2_SITES}
    for j in range(3):
        sq = tuple(2 if t == j else 0 for t in range(3))
        pr = tuple(0 if t == j else 1 for t in range(3))
        support |= {(i[sq], i[pr]), (i[pr], i[sq])}
    off = [H[r, c] for r in range(6) for c in range(6) if (r, c) not in support]
    assert np.abs(off).max() == 0
    eig = np.linalg.eigvalsh(H)
    singular = abs(complex(psi) ** 3 - 1) < 1e-12
    assert (np.sum(eig > 1e-6) == 3) if singular else (eig.min() > 0)


def _theta3(j, zeta, Om, L=30):
    return mp.fsum(
        mp.exp(3j * mp.pi * Om * (m + mp.mpf(j) / 3) ** 2 + 6j * mp.pi * (m + mp.mpf(j) / 3) * zeta)
        for m in range(-L, L + 1)
    )


@pytest.mark.parametrize("Om", ["0.13+0.71j", "-0.4+1.3j", "1.1+0.45j"])
def test_identity_behind_the_formula_below_one(Om):
    """F(0) + F(1/2) = 0, F = theta_{3,1}(theta_{3,0}^3 - theta_{3,1}^3), at generic modulus.

    The psi < 1 and two-root formulas use it.  It follows from consistency of the
    product formula; this checks it directly.
    """
    with mp.workdps(40):
        o = mp.mpc(complex(Om))
        F = [
            _theta3(1, z, o) * (_theta3(0, z, o) ** 3 - _theta3(1, z, o) ** 3)
            for z in (0, mp.mpf(1) / 2)
        ]
        assert abs(F[0] + F[1]) < mp.mpf(10) ** -30 * abs(F[0])


def test_identity_behind_the_formula_below_one_in_q_expansion():
    """The same identity coefficientwise through p^3000, p = q^(1/6)."""
    N = 3000

    def theta(j, sign):  # theta_{3,j}: p^{(3m+j)^2} w^{3m+j}, w = sign at zeta = 0, 1/2
        out = {}
        for m in range(-25, 26):
            if (3 * m + j) ** 2 <= N:
                out[(3 * m + j) ** 2] = out.get((3 * m + j) ** 2, 0) + sign ** (3 * m + j)
        return out

    def mul(A, B):
        C = {}
        for e, a in A.items():
            for f, b in B.items():
                if e + f <= N:
                    C[e + f] = C.get(e + f, 0) + a * b
        return C

    total = {}
    for sign in (1, -1):
        t0, t1 = theta(0, sign), theta(1, sign)
        c0, c1 = mul(mul(t0, t0), t0), mul(mul(t1, t1), t1)
        diff = {e: c0.get(e, 0) - c1.get(e, 0) for e in set(c0) | set(c1)}
        for e, v in mul(t1, diff).items():
            total[e] = total.get(e, 0) + v
    assert not any(total.values())


# --------------------------------------------------------------------------
# level three
# --------------------------------------------------------------------------


def test_k3_sites_follow_the_package_order():
    from posture.core.monomials import compositions

    assert tuple(tuple(int(x) for x in a) for a in allowed_sites(3, 3)) == hesse.K3_SITES
    assert tuple(compositions(3, 3)) == hesse.K3_MONOMIALS


@pytest.mark.parametrize("psi", [3.0, 1.2, 0.9, 0.5, -1.0, 2 + 3j, 0.3 + 0.8j, 1 + 0.05j, W + 0.05])
def test_k3_balanced_by_tmap_quadrature(psi):
    """The level-three formula solves Donaldson's balanced equation, real and complex psi."""
    n = 160 if abs(psi - 1) < 0.1 or abs(psi - W) < 0.1 else 128
    H = hesse.k3_balanced_matrix(psi)
    assert hesse.tmap_residual(psi, H, n, sites=hesse.K3_SITES) < 1e-12


@pytest.mark.parametrize("T", [2.0, 4.0])
def test_k3_characters_diagonalise_the_tate_gram(T):
    """Exact Tate-curve Gram (real q, psi > 1): characters orthogonal, norms as `k3_norms`."""
    from posture.exact.tate import gram

    with mp.workdps(40):
        G = gram(3, mp.mpf(T), list(hesse.K3_MONOMIALS), mp, mp.mpf(10) ** -45)
        psi = mp.re(hesse.hesse_parameter(1j * mp.mpf(T) / (2 * mp.pi), 30))
        chars = hesse.k3_characters()
        E = mp.matrix(10, 9)
        for j, (_, coeffs, _) in enumerate(chars):
            for a, c in coeffs.items():
                E[hesse.K3_MONOMIALS.index(a), j] = c
        Gc = E.T * G * E.apply(mp.conj)
        norms = hesse.k3_norms(psi, 30)
        for i in range(9):
            assert abs(mp.re(Gc[i, i]) / mp.re(Gc[0, 0]) / norms[i] - 1) < mp.mpf(10) ** -25
            for j in range(9):
                if i != j:
                    assert abs(Gc[i, j]) < mp.mpf(10) ** -25 * abs(Gc[i, i])


@pytest.mark.parametrize("T", [2.0, 4.0])
def test_k3_ambient_is_the_tate_pseudo_inverse(T):
    """basis="ambient" is conj(G^+) for the exact Gram of all ten cubics (real q)."""
    from posture.exact.tate import gram

    with mp.workdps(40):
        G = gram(3, mp.mpf(T), list(hesse.K3_MONOMIALS), mp, mp.mpf(10) ** -45)
        psi = float(mp.re(hesse.hesse_parameter(1j * mp.mpf(T) / (2 * mp.pi), 30)))
    Hp = np.linalg.pinv(np.array(G.tolist(), dtype=complex), rcond=1e-12).conj()
    Hp /= np.abs(np.diag(Hp)).max()
    assert np.abs(hesse.k3_balanced_matrix(psi, basis="ambient") - Hp).max() < 1e-12


@pytest.mark.parametrize("psi", [2 + 3j, 0.5, -1.0, W + 0.05])
def test_k3_allowed_and_ambient_give_one_potential(psi):
    """On the curve the two bases give the same Kahler potential, up to scale."""
    Z = hesse.curve_points(psi, 16)

    def potential(sites, H):
        S = np.stack([Z[:, 0] ** a[0] * Z[:, 1] ** a[1] * Z[:, 2] ** a[2] for a in sites], -1)
        return np.einsum("pa,ab,pb->p", S, H, S.conj()).real

    ratio = potential(hesse.K3_MONOMIALS, hesse.k3_balanced_matrix(psi, basis="ambient"))
    ratio /= potential(hesse.K3_SITES, hesse.k3_balanced_matrix(psi))
    assert np.ptp(ratio) < 1e-12 * ratio.mean()


def test_k3_norm_limits():
    """Large psi: |3 psi|^2 and |3 psi|^{4/3} relative to xyz; each finite singular
    member psi = c collapses exactly six characters, like |psi - c|^{2/3}."""
    with mp.workdps(40):
        big = mp.mpf(10) ** 8
        n = hesse.k3_norms(big, 30)
        assert abs(n[1] / abs(3 * big) ** 2 - 1) < 1e-20
        assert all(abs(n[i] / abs(3 * big) ** (mp.mpf(4) / 3) - 1) < 1e-7 for i in range(3, 9))
        d1, d2 = mp.mpf(10) ** -12, mp.mpf(10) ** -15
        for c in (1, mp.expjpi(mp.mpf(2) / 3), mp.expjpi(mp.mpf(4) / 3)):
            n1, n2 = hesse.k3_norms(c + d1, 30), hesse.k3_norms(c + d2, 30)
            ratios = [a / b for a, b in zip(n1, n2, strict=True)]
            # (d1/d2)^{2/3} = 100 for the six that collapse, 1 for the three that survive
            assert sorted(round(float(r)) for r in ratios) == [1, 1, 1] + [100] * 6


#: The two linear maps of the level-three proof (module docstring of posture.exact.hesse),
#: as character -> (image, kappa).  Fourier: v(z) = kappa v'(L) with L_j = sum_m w^{jm} z_m;
#: rotation: v(x, y, w z) = kappa v'(x, y, z).
_FOURIER = {
    "A1": ("B1", 1 / 3),
    "A2": ("B2", 1 / 3),
    "B1": ("A2", 1 / 9),
    "B2": ("A1", 1 / 9),
    "C11": ("C12", np.exp(-1j * np.pi / 6) / np.sqrt(27)),
    "C12": ("C22", np.exp(1j * np.pi / 6) / np.sqrt(27)),
    "C21": ("C11", np.exp(1j * np.pi / 6) / np.sqrt(27)),
    "C22": ("C21", np.exp(-1j * np.pi / 6) / np.sqrt(27)),
}
_ROTATION = {
    "xyz": ("xyz", W),
    "A1": ("A1", 1),
    "A2": ("A2", 1),
    "B1": ("C11", 1),
    "C11": ("C12", 1),
    "C12": ("B1", 1),
    "B2": ("C22", W),
    "C21": ("B2", W),
    "C22": ("C21", W),
}
_DFT = np.array([[1, 1, 1], [1, W, W**2], [1, W**2, W]])  # L = _DFT z


def _character_polys():
    """Each Hesse character as a function of (x, y, z), keyed by its short name."""

    def poly(coeffs):
        return lambda X, Y, Z: sum(c * X ** a[0] * Y ** a[1] * Z ** a[2] for a, c in coeffs)

    return {
        name.split(" =")[0]: poly([(a, complex(c)) for a, c in vec.items()])
        for name, vec, _ in hesse.k3_characters()
    }


def test_k3_fourier_map_on_the_characters():
    """Lemma B: v(z) = kappa v'(L) as polynomials, and xyz = L0 L1 L2 / (3 (psi - 1)) on
    C_psi, whose image is C_psi' with psi' = (psi + 2) / (psi - 1)."""
    v = _character_polys()
    rng = np.random.default_rng(0)
    L = rng.normal(size=(3, 40)) + 1j * rng.normal(size=(3, 40))
    z = np.linalg.solve(_DFT, L)
    for name, (img, kappa) in _FOURIER.items():
        assert np.allclose(v[name](*z), kappa * v[img](*L), rtol=1e-12, atol=1e-12)
    for psi in (2 + 3j, -0.7, 0.4 - 0.2j):
        Z = hesse.curve_points(psi, 8)
        L = Z @ _DFT.T
        assert np.allclose(Z.prod(1), L.prod(1) / (3 * (psi - 1)), rtol=1e-12)
        assert np.allclose((L**3).sum(1), 3 * (psi + 2) / (psi - 1) * L.prod(1), rtol=1e-12)


def test_k3_rotation_on_the_characters():
    """Lemma C: v(x, y, w z) = kappa v'(x, y, z) with |kappa| = 1; it maps C_psi to
    C_{w^2 psi} and S_v' = w S_v."""
    v = _character_polys()
    S = {n.split(" =")[0]: {complex(c) for c in s} for n, _, s in hesse.k3_characters()}
    rng = np.random.default_rng(1)
    X, Y, Z = rng.normal(size=(3, 40)) + 1j * rng.normal(size=(3, 40))
    for name, (img, kappa) in _ROTATION.items():
        assert abs(abs(kappa) - 1) < 1e-15
        assert np.allclose(v[name](X, Y, W * Z), kappa * v[img](X, Y, Z), rtol=1e-12, atol=1e-12)
        assert sorted(np.round(np.angle([W * c for c in S[name]]), 9)) == sorted(
            np.round(np.angle(list(S[img])), 9)
        )


@pytest.mark.parametrize("psi", [2 + 3j, 0.3 - 0.8j, -4.0, 0.5])
def test_k3_norms_are_fourier_and_rotation_covariant(psi):
    """The formula obeys both lemmas exactly: r(psi) = 9 |kappa|^2 |psi - 1|^2 r'(psi')
    and r(psi) = r'(w psi), r being the norm relative to xyz."""
    names = [n.split(" =")[0] for n, _, _ in hesse.k3_characters()]
    with mp.workdps(30):
        p = mp.mpc(psi)
        r = dict(zip(names, hesse.k3_norms(p, 25), strict=True))
        rf = dict(zip(names, hesse.k3_norms((p + 2) / (p - 1), 25), strict=True))
        rw = dict(zip(names, hesse.k3_norms(p * mp.expjpi(mp.mpf(2) / 3), 25), strict=True))
        for name, (img, kappa) in _FOURIER.items():
            k2 = 1 / mp.mpf(round(abs(kappa) ** -2))  # |kappa|^2 = 1/9, 1/81, 1/27 exactly
            assert abs(r[name] / (9 * k2 * abs(p - 1) ** 2 * rf[img]) - 1) < 1e-20
        for name, (img, _) in _ROTATION.items():
            assert abs(r[name] / rw[img] - 1) < 1e-20


@pytest.mark.parametrize("sign", [1, -1])
def test_k3_cusp_expansion(sign):
    """At psi = 1 +- e, with H[|z_i|^4|z_j|^2] = 1 (ambient basis), every entry is
    h1 + c e^{2/3} + d (+-e) + O(e^{4/3}): an ordinary cusp, as in the note."""
    e = 1e-6
    idx = {m: j for j, m in enumerate(hesse.K3_MONOMIALS)}
    H = hesse.k3_balanced_matrix(1 + sign * e, basis="ambient")
    H = H / H[idx[(2, 1, 0)], idx[(2, 1, 0)]].real
    r = 3 ** (2 / 3) / 288
    expected = {  # (a, b): (h1, c, d)
        ((3, 0, 0), (3, 0, 0)): (1 / 3, 11 * r, -1 / 9),
        ((1, 1, 1), (1, 1, 1)): (0, 27 * r, 0),
        ((3, 0, 0), (1, 1, 1)): (0, 27 * r, 0),
        ((3, 0, 0), (0, 3, 0)): (-1 / 6, 35 * r, 1 / 18),
        ((2, 1, 0), (0, 2, 1)): (-1 / 2, 72 * r, 0),
    }
    for (a, b), (h1, c, d) in expected.items():
        series = h1 + c * e ** (2 / 3) + d * sign * e
        assert abs(H[idx[a], idx[b]] - series) < 1e-8


def test_k3_basis_rules():
    with pytest.raises(ValueError, match="basis"):
        hesse.k3_balanced_matrix(1.5, basis="theta")
    with pytest.raises(ValueError, match="psi = 0"):
        hesse.k3_balanced_matrix(0.0)
    assert np.isfinite(hesse.k3_balanced_matrix(0.0, basis="ambient")).all()
