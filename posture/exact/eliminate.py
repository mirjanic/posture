"""Pluggable elimination backends for the exact equal-volume systems.

`closed_form` reduces the equal-volume Laguerre problem to a zero-dimensional
polynomial system in Q[theta]; solving it means eliminating all but one
unknown per coordinate.  That last step is delegated to a backend behind the
`EliminationBackend` protocol, so the symbolic-numeric boundary is the only
place that depends on the CAS.

Both backends implement the same algorithm and return the same shape: for
each unknown u the lex Groebner basis with u last contains the elimination
ideal's generator in Q[u]; the irreducible factor carrying the numeric
reference value is the coordinate's minimal polynomial, and its real root
nearest the reference is the exact value -- in radicals when the degree is at
most 4, as an exact CRootOf otherwise.  A degree-1 system is linear and goes
to `linsolve`, which is what makes the torus (d = 1) scale to any k.

- `SympyBackend` runs the elimination in-process with sympy.
- `SageBackend` serialises the system over QQ to a temporary .sage script,
  runs SageMath as a subprocess and parses back the per-coordinate minimal
  polynomials (as primitive integer polynomials, matching the sympy output
  coefficient-for-coefficient) and the selected roots; the exact root
  expressions are then rebuilt with the shared `_root_nearest`, so the two
  backends return structurally identical results.
"""

from __future__ import annotations

import json
import logging
import os
import shutil
import subprocess
import tempfile
from collections.abc import Iterable, Sequence
from pathlib import Path
from typing import Protocol, TypedDict, cast

import sympy as sp

__all__ = [
    "EliminationBackend",
    "SageBackend",
    "Solution",
    "SympyBackend",
    "get_backend",
    "system_degree",
]

logger = logging.getLogger(__name__)


class Solution(TypedDict):
    """Result of an elimination: exact values and minimal polynomials."""

    values: dict[sp.Symbol, sp.Expr]
    minpolys: dict[sp.Symbol, sp.Poly | None]


class EliminationBackend(Protocol):
    """Structural interface of a polynomial-elimination backend."""

    name: str

    def solve(
        self,
        eqs: Sequence[sp.Expr],
        unknowns: Sequence[sp.Symbol],
        reference: Sequence[float],
        radicals: bool = True,
    ) -> Solution | None:
        """Exact values for the branch nearest the numeric `reference`.

        Returns {"values": {symbol: exact}, "minpolys": {symbol: Poly | None}},
        or None if nothing could be recovered.
        """
        ...


# ---------------------------------------------------------------------------
# backend selection
# ---------------------------------------------------------------------------


def get_backend(backend: str | EliminationBackend = "auto") -> EliminationBackend:
    """Resolve a backend name to an instance: "auto", "sympy" or "sage".

    "auto" prefers SageMath when an executable is discoverable and falls back
    to sympy.  Requesting "sage" with no SageMath available raises
    RuntimeError; passing an `EliminationBackend` instance returns it
    unchanged.
    """
    if not isinstance(backend, str):
        return backend
    if backend == "auto":
        exe = SageBackend.find()
        return SageBackend(exe) if exe is not None else SympyBackend()
    if backend == "sympy":
        return SympyBackend()
    if backend == "sage":
        exe = SageBackend.find()
        if exe is None:
            raise RuntimeError(
                "elimination backend 'sage' requested but no SageMath executable was "
                "found; set the POSTURE_SAGE environment variable to the sage binary "
                "or install SageMath"
            )
        return SageBackend(exe)
    raise ValueError(f"unknown elimination backend {backend!r}; use 'auto', 'sympy' or 'sage'")


# ---------------------------------------------------------------------------
# shared machinery
# ---------------------------------------------------------------------------


def system_degree(eqs: Sequence[sp.Expr], unknowns: Sequence[sp.Symbol]) -> int:
    """Total degree of the system; 1 means the solution is forced rational."""
    return max((sp.Poly(e, *unknowns).total_degree() for e in eqs if e.free_symbols), default=0)


def _coordinate_minpoly(
    live: Sequence[sp.Expr], unknowns: Sequence[sp.Symbol], u: sp.Symbol, ref: float
) -> sp.Poly | None:
    """Minimal polynomial of the coordinate u, by lex elimination of the rest.

    Ordering the other unknowns above u makes the Groebner basis contain a
    generator of the elimination ideal in Q[u]; that generator can be a proper
    multiple of the minimal polynomial, so the irreducible factor carrying the
    root is selected using the numeric value.
    """
    others = [v for v in unknowns if v != u]
    G = sp.groebner(live, *[*others, u], order="lex")
    uni = [g for g in G.exprs if g.free_symbols <= {u} and g != 0]
    if not uni:
        return None
    p = min(uni, key=lambda g: sp.degree(g, u))
    facs = [f for f, _ in sp.factor_list(p)[1] if sp.degree(f, u) >= 1]
    if not facs:
        return None

    def dist(f: sp.Expr) -> float:
        try:
            return min(abs(complex(r) - ref) for r in sp.Poly(f, u).nroots())
        except (TypeError, ValueError, sp.PolynomialError):
            return float("inf")

    return sp.Poly(min(facs, key=dist), u)


def _root_nearest(poly: sp.Poly, u: sp.Symbol, ref: float, radicals: bool = True) -> sp.Expr | None:
    """The real root of `poly` nearest `ref`, in radicals where sympy can."""
    if radicals and poly.degree() <= 4:
        try:
            real = [c for c in sp.solve(poly.as_expr(), u) if abs(complex(sp.N(c)).imag) < 1e-12]
            if real:
                return min(real, key=lambda c: abs(complex(sp.N(c)).real - ref))
        except (NotImplementedError, TypeError, ValueError):
            pass
    roots = sp.real_roots(poly)
    return min(roots, key=lambda r: abs(float(r) - ref)) if roots else None


def _primitive_poly(coeffs: Sequence[tuple[int, int]], u: sp.Symbol) -> sp.Poly:
    """sympy Poly over ZZ from ascending (numerator, denominator) coefficients.

    Normalised to content 1 with positive leading coefficient, which is the
    form `sympy.polys.factor_list` returns -- so a minimal polynomial computed
    by the Sage backend is coefficient-identical to the sympy one.
    """
    poly = sp.Poly.from_list([sp.Rational(n, d) for n, d in reversed(coeffs)], u)
    _content, prim = poly.primitive()
    return prim.neg() if prim.LC() < 0 else prim


# ---------------------------------------------------------------------------
# sympy, in process
# ---------------------------------------------------------------------------


class SympyBackend:
    """In-process elimination with sympy (linsolve fast path when degree <= 1).

    A linear system (d = 1, i.e. the torus) goes to `linsolve`, which scales
    to any number of unknowns.  Otherwise each coordinate is handled by
    Groebner elimination: `sympy.solve` fails outright on these systems once
    there is more than one unknown, while elimination gives the coordinate's
    minimal polynomial directly -- which is the exact answer whether or not
    the degree happens to be low enough for radicals.
    """

    name = "sympy"

    @staticmethod
    def find() -> str | None:
        """The import name, for symmetry with `SageBackend.find`; never None."""
        return "sympy"

    def solve(
        self,
        eqs: Sequence[sp.Expr],
        unknowns: Sequence[sp.Symbol],
        reference: Sequence[float],
        radicals: bool = True,
    ) -> Solution | None:
        """Exact values for the branch nearest the numeric `reference`."""
        if not unknowns:
            return dict(values={}, minpolys={})
        live = [e for e in eqs if e.free_symbols]

        if system_degree(eqs, unknowns) <= 1:
            # linsolve is typed too loosely for the checker to see the tuples
            sols = cast("Iterable[tuple[sp.Expr, ...]]", sp.linsolve(live, unknowns))
            for tup in sols:
                if not any(v.free_symbols for v in tup):  # skip underdetermined
                    return dict(
                        values=dict(zip(unknowns, tup, strict=True)),
                        minpolys=dict.fromkeys(unknowns),
                    )
            return None

        values: dict[sp.Symbol, sp.Expr] = {}
        minpolys: dict[sp.Symbol, sp.Poly | None] = {}
        for u, ref in zip(unknowns, reference, strict=True):
            p = _coordinate_minpoly(live, unknowns, u, ref)
            if p is None:
                return None
            r = _root_nearest(p, u, ref, radicals)
            if r is None:
                return None
            values[u], minpolys[u] = r, p
        return dict(values=values, minpolys=minpolys)


# ---------------------------------------------------------------------------
# SageMath, as a subprocess
# ---------------------------------------------------------------------------

_SAGE_SCRIPT = r"""
import json

PAYLOAD = json.loads(r'''@@PAYLOAD@@''')


def _build(R, terms):
    p = R.zero()
    names = list(R.variable_names())
    for t in terms:
        p += QQ(t["num"]) / QQ(t["den"]) * R.monomial(*[t["exps"].get(nm, 0) for nm in names])
    return p


def _coord_minpoly(eqs, names, target, ref):
    others = [v for v in names if v != target]
    R = PolynomialRing(QQ, others + [target], order="lex")
    G = R.ideal([_build(R, e) for e in eqs]).groebner_basis()
    uni = [g for g in G if g != 0 and set(map(str, g.variables())) <= {target}]
    if not uni:
        return None
    p = min(uni, key=lambda g: g.degree())
    facs = [f for f, _m in p.factor() if f.degree() >= 1]
    if not facs:
        return None
    RU = QQ[target]
    fus = [RU(f) for f in facs]

    def dist(h):
        return min(abs(complex(r) - ref) for r, _m in h.roots(ring=CC))

    pick = min(fus, key=dist)
    real = [complex(r) for r, _m in pick.roots(ring=CC)
            if abs(complex(r).imag) <= 1e-9 * max(1.0, abs(complex(r).real))]
    sel = min((r.real for r in real), key=lambda x: abs(x - ref)) if real else None
    return {
        "degree": int(pick.degree()),
        "coeffs": [[int(c.numerator()), int(c.denominator())] for c in pick.list()],
        "selected": None if sel is None else float(sel),
    }


OUT = {}
NAMES = PAYLOAD["unknowns"]
for i, name in enumerate(NAMES):
    OUT[name] = _coord_minpoly(PAYLOAD["eqs"], NAMES, name, PAYLOAD["reference"][i])
print("POSTURE_RESULT:" + json.dumps(OUT))
"""

#: Marker prefixing the JSON result line on the subprocess's stdout.
_RESULT_MARKER = "POSTURE_RESULT:"


class SageBackend:
    """Elimination through a SageMath subprocess (Singular Groebner bases).

    The system is serialised over QQ -- every equation as a list of
    (exponent vector, numerator, denominator) terms -- into a temporary
    .sage script, which recomputes the per-coordinate elimination and returns
    the minimal-polynomial coefficients plus the numeric root nearest the
    reference.  The exact root expression is rebuilt with the shared
    `_root_nearest`, and cross-checked against the subprocess's selection.
    """

    name = "sage"

    def __init__(self, executable: str | None = None, timeout: float = 600.0) -> None:
        self.executable = executable if executable is not None else self.find()
        if self.executable is None:
            raise RuntimeError(
                "no SageMath executable found; set the POSTURE_SAGE environment "
                "variable to the sage binary or install SageMath"
            )
        self.timeout = timeout

    @staticmethod
    def find() -> str | None:
        """Locate a sage executable: $POSTURE_SAGE, then PATH, then a miniforge install.

        The miniforge location is ``~/miniforge3/envs/sage/bin/sage``.
        """
        env = os.environ.get("POSTURE_SAGE")
        if env:
            return env
        on_path = shutil.which("sage")
        if on_path:
            return on_path
        fallback = Path.home() / "miniforge3" / "envs" / "sage" / "bin" / "sage"
        return str(fallback) if fallback.exists() else None

    @staticmethod
    def _serialise(
        live: Sequence[sp.Expr], unknowns: Sequence[sp.Symbol], reference: Sequence[float]
    ) -> str:
        """The system as JSON: per equation a list of {exps, num, den} terms."""
        names = [str(u) for u in unknowns]
        eqs = []
        for e in live:
            terms = []
            for monom, c in sp.Poly(e, *unknowns).terms():
                r = sp.Rational(c)
                terms.append(
                    {
                        "exps": {names[t]: int(x) for t, x in enumerate(monom) if x},
                        "num": int(r.p),
                        "den": int(r.q),
                    }
                )
            eqs.append(terms)
        return json.dumps(
            {"unknowns": names, "reference": [float(r) for r in reference], "eqs": eqs}
        )

    def _run(self, payload: str) -> dict[str, dict | None]:
        """Run the .sage script in a subprocess and parse the result line."""
        script = _SAGE_SCRIPT.replace("@@PAYLOAD@@", payload)
        with tempfile.NamedTemporaryFile(
            mode="w", suffix=".sage", prefix="posture_elim_", delete=False
        ) as fh:
            fh.write(script)
            path = fh.name
        try:
            logger.info("running sage elimination in %s", self.executable)
            proc = subprocess.run(
                [str(self.executable), path],
                capture_output=True,
                text=True,
                timeout=self.timeout,
            )
        except FileNotFoundError as exc:
            raise RuntimeError(
                f"SageMath executable {self.executable!r} could not be started"
            ) from exc
        except subprocess.TimeoutExpired as exc:
            raise RuntimeError(
                f"SageMath elimination exceeded the {self.timeout:g}s timeout"
            ) from exc
        finally:
            os.unlink(path)
        if proc.returncode != 0:
            raise RuntimeError(
                f"sage subprocess failed (exit {proc.returncode}):\n{proc.stderr.strip()}"
            )
        for line in proc.stdout.splitlines():
            if line.startswith(_RESULT_MARKER):
                return json.loads(line[len(_RESULT_MARKER) :])  # type: ignore[no-any-return]
        raise RuntimeError(
            f"sage subprocess produced no result line; stdout was:\n{proc.stdout.strip()}"
        )

    def solve(
        self,
        eqs: Sequence[sp.Expr],
        unknowns: Sequence[sp.Symbol],
        reference: Sequence[float],
        radicals: bool = True,
    ) -> Solution | None:
        """Exact values for the branch nearest the numeric `reference`."""
        if not unknowns:
            return dict(values={}, minpolys={})
        live = [e for e in eqs if e.free_symbols]
        result = self._run(self._serialise(live, unknowns, reference))

        values: dict[sp.Symbol, sp.Expr] = {}
        minpolys: dict[sp.Symbol, sp.Poly | None] = {}
        for u, ref in zip(unknowns, reference, strict=True):
            entry = result.get(str(u))
            if entry is None:
                return None
            p = _primitive_poly(entry["coeffs"], u)
            r = _root_nearest(p, u, ref, radicals)
            if r is None:
                return None
            selected = entry["selected"]
            if selected is None or abs(complex(sp.N(r)) - float(selected)) > 1e-6:
                raise RuntimeError(
                    f"root selection mismatch between sage ({selected}) and the "
                    f"rebuilt exact root ({r}) for {u}; refusing to guess"
                )
            values[u], minpolys[u] = r, p
        return dict(values=values, minpolys=minpolys)
