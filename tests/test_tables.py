"""Smoke tests for the tabulation CLIs: posture.matrix and posture.monomials."""

import csv
import math
import os

import pytest

from posture.analysis.offdiagonal import entry_exponent, monomials
from posture.matrix import matrix_rows
from posture.monomials import build
from posture.reference import torus_floor_law
from posture.solver.laguerre import LaguerreProblem

MATRIX_COLUMNS = [
    "n",
    "k",
    "alpha",
    "beta",
    "kind",
    "phi",
    "prefactor",
    "codim",
    "route",
    "cost",
    "orbit_alpha",
]

MONOMIAL_COLUMNS_N3 = [
    "a1",
    "a2",
    "a3",
    "alpha",
    "orbit",
    "multiplicity",
    "f",
    "F",
    "cell_volume",
    "f_floor_conjecture",
    "f_continuum",
]


def test_matrix_rows_columns_and_kinds():
    """matrix_rows carries the documented columns and entry classes."""
    P = LaguerreProblem(3, 2).solve(tol=1e-12)
    rows = matrix_rows(P)
    assert rows
    for r in rows:
        assert list(r.keys()) == MATRIX_COLUMNS
        assert r["kind"] in {"allowed-diagonal", "forbidden-diagonal", "off-diagonal"}
        assert r["n"] == 3
        assert r["k"] == 2
    # the allowed-diagonal entries reproduce the solved exponents f
    tab = P.table()
    for r in rows:
        if r["kind"] == "allowed-diagonal":
            a = tuple(int(x) for x in r["alpha"].split())
            key = tuple(sorted(a, reverse=True))
            assert r["phi"] == pytest.approx(tab[key], abs=1e-9)


@pytest.mark.parametrize("k", [2, 3])
def test_matrix_exponent_symmetry(k):
    """phi(alpha, beta) = phi(beta, alpha): the exponent is Hermitian."""
    P = LaguerreProblem(3, k).solve(tol=1e-12)
    for a in monomials(3, k):
        for b in monomials(3, k):
            if a >= b:
                continue
            r_ab = entry_exponent(P, a, b)
            r_ba = entry_exponent(P, b, a)
            assert (r_ab["phi"] is None) == (r_ba["phi"] is None), (a, b)
            if r_ab["phi"] is not None:
                assert float(r_ab["phi"]) == pytest.approx(float(r_ba["phi"]), abs=1e-9)


@pytest.mark.parametrize("k", [2, 3])
def test_matrix_cauchy_schwarz(k):
    """H is PSD, so phi(a, b) >= (phi(a, a) + phi(b, b)) / 2 entrywise."""
    P = LaguerreProblem(3, k).solve(tol=1e-12)
    rows = matrix_rows(P)
    diag = {r["alpha"]: r["phi"] for r in rows if r["alpha"] == r["beta"]}
    for r in rows:
        phi_aa = diag[r["alpha"]]
        phi_bb = diag[r["beta"]]
        assert r["phi"] >= 0.5 * (phi_aa + phi_bb) - 1e-6, r


def test_monomials_csv_roundtrip(tmp_path):
    """build() writes one CSV row per allowed monomial, re-readable by DictReader."""
    P, rows, path = build(3, 3, out=str(tmp_path), verbose=False)
    assert path is not None
    assert os.path.exists(path)
    with open(path, newline="") as fh:
        read = list(csv.DictReader(fh))
    assert len(read) == P.N == len(rows)
    assert list(read[0].keys()) == MONOMIAL_COLUMNS_N3
    for row in read:
        alpha = tuple(int(x) for x in row["alpha"].split())
        # n = 3 is exact: the f column equals the floor law
        assert float(row["f"]) == pytest.approx(torus_floor_law(alpha, 3), abs=1e-6)
        assert float(row["F"]) == pytest.approx(float(row["f"]) / 3, abs=1e-9)
        assert float(row["cell_volume"]) == pytest.approx(P.target, rel=1e-6)


def test_monomials_coefficient_columns(tmp_path):
    """--psi adds t, lambda, coeff, log10_coeff with coeff = |n psi|^-f."""
    _, rows, _ = build(3, 2, out=str(tmp_path), psi=1e6, verbose=False)
    t = math.log(3 * 1e6)
    for r in rows:
        assert r["t"] == pytest.approx(t)
        assert r["lambda"] == pytest.approx(-t * r["f"])
        assert r["log10_coeff"] == pytest.approx(-t * r["f"] / math.log(10.0))
        assert r["coeff"] == pytest.approx(math.exp(-t * r["f"]))
