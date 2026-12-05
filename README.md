# posture

`posture` computes the large complex structure limit of balanced metrics on the Calabi-Yau
hypersurfaces

```math
X_\tau=\Bigl\{\prod_{i=1}^n z_i=\tau P(z)\Bigr\}\subset\mathbb P^{n-1},\qquad \tau\to0,
```

where $P$ is an admissible polynomial of degree $n$. At a fixed degree $k$ the diagonal entries
of the balanced matrix follow power laws in $\lvert\tau\rvert$, whose exponents solve an
equal-volume problem for Laguerre cells on the essential skeleton. The repository holds the
Python package that solves this problem, together with the scripts behind the paper and their
results. It also holds a Lean formalisation of the paper's combinatorial core. The paper is *Balanced metric potentials at the large complex structure limit* by
P. Berglund, T. Hübsch, V. Jejjala, V. Mirjanić and C. Mishra.

## The equal-volume problem

The essential skeleton of the family is the boundary $B=\partial\Delta^{n-1}$ of the simplex
$\Delta^{n-1}=\{y\in\mathbb R^n_{\ge0}:\sum_i y_i=1\}$. On $B$ we use the probability measure
$\nu$ that has the same constant density on every facet. The degree-$k$ monomials not divisible
by $z_1\cdots z_n$ are the $z^{k\alpha}$ with $\alpha$ in

```math
\mathcal A_k=A\cap k^{-1}\mathbb Z^n,\qquad
A=\Bigl\{\alpha\in\mathbb R^n_{\ge0}:\sum_i\alpha_i=1,\ \min_i\alpha_i=0\Bigr\},
```

and $N$ is their number. Weights $v=(v_\alpha)$ divide $B$ into the Laguerre cells

```math
\mathrm{Lag}^v_\alpha=\{y\in B:2\alpha\cdot y+v_\alpha\le2\gamma\cdot y+v_\gamma
\text{ for all }\gamma\in\mathcal A_k\}.
```

There is a unique weight vector $f$ with $\min f=0$ whose cells all have volume
$\nu(\mathrm{Lag}^f_\alpha)=1/N$. The paper proves that, once the balanced matrix is normalised
by $\max_\alpha H_{\alpha\alpha}=1$,

```math
H_{\alpha\alpha}=\lvert\tau\rvert^{kf_\alpha+o(1)}\qquad(\tau\to0),
```

and that the correlation matrix of the monomials tends to the identity. The weights depend only
on $n$ and $k$, not on $P$. For the elliptic curves ($n=3$) they follow the floor law
$f_\alpha=-ab+k^{-2}\lfloor k^2/4\rfloor$ for $\alpha=(a,b,0)$ up to permutation. For $n\ge4$
they are algebraic numbers: on the quartic K3 surface at $k=2$ the pure squares $z_i^2$ have
exponent $2f_{e_i}=2/3-2\sqrt{10}/15$. As $k\to\infty$ the weights converge uniformly to a
continuous potential on $A$. This limit is Legendre dual to the semi-flat metric potential on
$B$.

## Installation

The package needs Python 3.12 or later. Its environment is managed with
[uv](https://docs.astral.sh/uv/):

```bash
git clone https://github.com/mirjanic/posture
cd posture
uv sync --extra viz --extra tables
```

The `viz` extra adds matplotlib for the figures. The `tables` extra adds pandas with pyarrow,
for parquet output.

## Computing the exponents

The `posture` command solves the problem at one degree or over a range of degrees and prints the
weights by orbit of the symmetric group. It writes a monomial by its integer exponent vector
$k\alpha$ and prints the exponent $kf_\alpha$ of $H_{\alpha\alpha}$:

```console
$ uv run posture --n 3 --k 4
  n=3 k= 4  sites=  12  orbits=  3  residual=8.8e-11     0.0s
    f(2 2 0) = 0   x3   (floor law 0)
    f(3 1 0) = 0.25   x6   (floor law 0.25)
    f(4 0 0) = 1   x3   (floor law 1)
```

```bash
uv run posture --n 3 --k 10 --certify        # exact rational certification
uv run posture --n 4 --kmax 12 --out tables  # k = 2, ..., 12, written to tables/exponents_n4.csv
uv run posture --n 4 --k 200 --split         # facet-split solver for large k
```

The same computations from Python:

```python
from posture import LaguerreProblem, solve_split

problem = LaguerreProblem(n=4, k=12).solve()
problem.table()                          # {orbit: k f_alpha}
problem.certify(problem.rationalise())   # cell volumes in exact arithmetic

solve_split(n=4, k=200).table()          # the same weights, solved on one facet
```

`LaguerreProblem` maximises the concave dual of the transport problem with L-BFGS-B and
polishes the result by damped Newton steps with the exact transport Hessian. The cell of a site
$\alpha$ meets only the facets $\{y_i=0\}$ with $\alpha_i=\max_j\alpha_j$. For this reason
`solve_split` can solve one flat transport problem on a single facet, which has the same
solution; it reaches degrees in the hundreds for the K3 surface.

For $n=3$ the equal-volume conditions are linear, so the weights are rational. In that case
`--certify` recomputes every cell in exact rational arithmetic and checks the volumes to zero.
For $n\ge4$ the conditions are piecewise polynomial of degree $n-2$ and the weights are
algebraic. Then `python -m posture.exact.closed_form --n 4 --k 2` derives the polynomial system
from the cell combinatorics of the numerical solution and solves it with sympy, or with SageMath
when it is given `--backend sage` (found through `$POSTURE_SAGE`, the `PATH` or a miniforge
environment named `sage`). For the Hesse pencil of plane cubics, `posture.exact` also computes
the balanced matrix by three independent routes: theta functions, the Tate curve and an exact
ring of Puiseux series. The module `posture.analysis.offdiagonal` computes candidate exponents
and prefactors of the off-diagonal entries from a selection rule together with an envelope
linear program.

## Lean formalisation

`lean/` is a Lean 4 project on Mathlib with the library `Posture`. It formalises Section 2 of
the paper, the equal-volume problem on the simplex boundary, and the limit argument of
Section 4 for an abstract basis; the geometric input enters as hypotheses. Calabi-Yau varieties,
their measures and balanced or Ricci-flat metrics are not formalised.

```bash
make bootstrap-lean   # the pinned Lean toolchain and the prebuilt Mathlib
make lean             # build the library and audit its axioms
make certify          # check the library against the trusted statements
```

`make lean` accepts `sorry` only in the declarations listed in `lean/deferred.json`, at present
two in `Posture/EqualVolume/HardVolumes.lean`, and requires every other declaration to use only
the axioms `propext`, `Classical.choice` and `Quot.sound`. `make certify` runs Comparator
against the statements in `lean/Verification/Challenge.lean`. [lean/README.md](lean/README.md)
describes the layout and the status of each result.

## Repository layout

| Path | Contents |
| --- | --- |
| `posture/core/` | sites and orbits, the skeleton charts, polytope volumes and the Laguerre cell geometry |
| `posture/solver/` | the dual problem, the facet-split solver and exact certification |
| `posture/analysis/` | off-diagonal entries, pencil reduction trees, fits in the degree and continuum diagnostics |
| `posture/exact/` | closed forms and independent computations for small cases |
| `posture/viz/` | figures of the K3 cells, with matplotlib or as TikZ |
| `tests/` | the test suite, which pins the numerical results |
| `scripts/` | the computations behind the numerical results of the paper ([scripts/README.md](scripts/README.md)) |
| `tables/` | their results ([tables/README.md](tables/README.md)) |
| `lean/` | the Lean formalisation ([lean/README.md](lean/README.md)) |
| `tooling/` | a memory-capped recorder for long runs and the Lean checks, with their tests |

## Checks

`make python` runs the tests, ruff, pyrefly and a smoke test of the command line. `make check`
adds the tests of the tooling and `make lean`.

The cell geometry has three details that a reimplementation must get right. Ties between
sites, or a site that reproduces a wall of its chart, give several constraints that define one
facet of a cell; they must be merged, with the facet measure shared equally, or that facet is
counted twice. The volume target gives every facet of $B$ lattice volume one, while the general
cell backend returns Euclidean volumes, so each chart is weighted by $d!$ with $d=n-2$. The
exact path needs the barycentric difference $2(\alpha_{v_1}-\alpha_{v_0})$ in the linearisation
of a chart. The dual is concave, and adding a constant to all weights leaves it unchanged. The
Newton steps therefore fix $\min_\alpha f_\alpha=0$ and project the Hessian off the constant
vector. Qhull is not thread-safe, and the package uses no threads.

## Citation

If you use `posture`, please cite the paper ([CITATION.cff](CITATION.cff)):

> P. Berglund, T. Hübsch, V. Jejjala, V. Mirjanić and C. Mishra, *Balanced metric potentials at
> the large complex structure limit*, 2026.

## Licence

`posture` is released under the [MIT licence](LICENSE).
