# Posture (Lean 4)

Lean 4 + Mathlib statements for Section 2 of *Balanced metric potentials at the large complex
structure limit*: equal-volume Laguerre cells on the simplex boundary `B`. A second part
(`Balanced/`) proves the limit argument of Section 4 for an abstract basis, together with
variants of it that are not in the paper. Equation and theorem numbers below are those of the
paper.

**Status.** The axiom audit checks 1106 declarations in 43 modules. All of them are proved
except two, which are deferred (see below); neither is a statement of the paper. Every proof is
built from named helper lemmas.

Proved for every measure `ν` with the four properties below:
- existence, uniqueness and symmetry of the equal-volume weights (Proposition 2.2, Proposition
  2.3, Theorem 2.4);
- the facet rule (Lemma 2.1);
- the volume formula (2.15) of Lemma 2.5 and the key step of Lemma 2.6;
- balancing (Proposition 2.7);
- the shape of the degree-two cells (Example 2.8).

Proved for the uniform measure `ν` of the paper:
- it has the four properties;
- each facet has mass `1/n`;
- the scaled facets of Example 2.8 have mass `q^(n-2)/n`;
- hence the degree-two weight of the pure powers, and the K3 value `2/3 - 2√10/15`.

Proved beyond Section 2, for continuous costs and positive target masses on any compact connected
space with a finite measure of full support (`Laguerre/Uniqueness`):
- two maximisers of the dual functional differ by a constant, with no hypothesis on ties
  (compare Example 3 of Staudt, Hundrieser and Munk, which the paper cites after Proposition
  2.3);
- hence every maximiser is invariant under each symmetry of the problem.

`Laguerre/Partitions` proves two further criteria for an arbitrary compact source. Null
level sets of pairwise cost differences give a maximiser with the prescribed positive
cell volumes, with no symmetry assumption. A disjoint measurable partition of prescribed
masses inside the closed cells certifies dual maximality even when those cells overlap.
On a connected source of full support with positive targets, ties at one maximiser persist
at every maximiser. These statements concern an abstract source; nothing about a particular
degeneration is formalised.

The source-projection route proves the existence and null-overlap statement of Theorem 2.4
for the monomial sites without constructing a symmetric maximiser. `Laguerre/SourceExpansion`
proves the raising-weight derivative, the upper bound on unique-owner volume, and the general
expanding-transfer contradiction. `EqualVolume/SourceProjection` constructs the actual
projection and its full-measure unique-owner carrier for every degree. `Simplex/SourceJacobian`
proves its branch Jacobian and the expansion inequality for the actual uniform boundary
measure on every Borel facet subset. `EqualVolume/UniformSourceProjection` combines them:
`SourceProjection.exists_isEqualVolume_uniform_sourceProjection` supplies equal-volume weights,
dual optimality and null overlaps for the monomial sites, with no degree cutoff.
The corresponding `nullTies_of_isMaxOn_uniform_sourceProjection` and
`isEqualVolume_of_isMaxOn_uniform_sourceProjection` apply to every maximiser. There is no
assumed measure-expansion law in these uniform-measure statements; the general source-measure
version keeps that geometric hypothesis explicit.

`Laguerre/SourceControl` also proves that a third section can exclude a recipient from an
exposed source set: activity gives a weak weight inequality, and a conditional source
expansion at equality makes it strict. Branch maps and measure expansion for complete
intersections are hypotheses. `Laguerre/MinPlusMatching` proves the sparse min-plus
contact-union identity, and that strict bijective matching implies exact equality of envelopes
and closed cells on arbitrary sources. This pointwise algebra needs no measure, topology or
symmetry. The converse for arbitrary weights is not formalised.
`Laguerre/Barriers` encloses every anchored optimiser between a strict lower
unique-owner volume barrier and a strict upper closed-cell volume barrier.
`Laguerre/CertifiedMatching` turns an enclosure and coefficient separation into
exact equality of the cells of two cost families, with an existence theorem for prescribed
targets. `Laguerre/ExposedReduction` restricts a wall optimiser to the problem with one
target merged into another. Reduced volume barriers that exclude the recipient
from the full exposed equality set then force a strict original weight gap.

`Laguerre/NormalForm` proves the strict-control criterion on a countable
almost-everywhere source-face cover. At positive-target optimisers, null overlaps
are equivalent to strict globally exposed normal-form inequalities. Its direct
barrier theorem certifies these inequalities for the original costs. The monomial
normal-form construction, the fixed-label affine level calculation and the actual source
measure are hypotheses.

`Laguerre/FaceCapacity` proves that the fixed labels' total target must supply
an exposed source face if an optimiser has null overlaps. A strict capacity
deficit therefore forces non-null overlaps. Counts, section bases and residue measures for an
actual complete intersection are hypotheses.

The results beyond the paper are covered by the build and the axiom audit, but they are not
among the Comparator statements.

Proved for Section 4 (`Balanced/`), for any finite set of sites with continuous costs on a
pseudo-metric space `V`, with no reference to monomials. Probability spaces `(Ω n, η n)` stand
for `X_τ` with its balancing measure, and maps `y n : Ω n → V` for the logarithmic map.
- Lemma 4.1 in any basis: Cauchy–Schwarz for the Gram matrix, and soft cells from section sizes
  that hold up to `e^{o(t)}`, the lower bound only off thin sets;
- the soft-cell masses (4.6) and the correlation bound (4.10) from the full balanced equation;
- the concentration lemma, allowing exceptional sets of vanishing mass (Lemma 3.3; the paper's
  case is the empty set);
- bounded spread (Lemma 4.2), the bound by `1/N` below on the masses of the limiting cells,
  subsequential rigidity (Theorem 4.3) and the convergence of the Gram exponents
  (Theorem 4.5);
- the vanishing of every quantity suppressed by the gap of two sites, and the resulting
  convergence `𝒞 → I` of the actual normalised Gram matrices;
- the tropical limit `-(1/t) log ∑ exp(-t x_r) → min x_r`, which passes from a basis of
  sections with known sizes to monomial exponents (not in the paper).

The hypotheses are bundled as `LimitSetting` (weak convergence of the image measures,
`t → ∞`), `CompactConnectedSupport` and `SoftCells` (what Lemma 4.1 provides), plus weights whose
closed cells all have volume `1/N`. The headline `Balanced.tendsto_of_sizes` gives the Gram
exponents from upper and lower bounds on the section sizes, required only off thin sets, from
null ties of the limiting cells, and from the diagonal of the balanced equation; this form is
not in the paper. `Balanced.tendsto_weights_and_correlationMatrix_of_sizes` instead assumes the
full balanced equation and proves both `θ → f` and `𝒞 → I`; it derives the diagonal soft-cell
masses from that equation. These are fixed finite-site statements. The abstract theorem
assumes normalised equal-volume weights; the Calabi–Yau collapse and section-size estimates
remain geometric inputs.
Not formalised: the bound on the cross terms that turns `𝒞 → I` into the monomial exponents.

The site and skeleton spaces are separate. `Balanced.Pairing` places sites in a real normed
space `M` and logarithmic positions in another space `N`, with a continuous bilinear pairing.
Its costs are `b(y) - scale * ⟨site r, y⟩`. The theorem
`Balanced.tendsto_weights_and_correlationMatrix_of_pairing_sizes` proves `θ → scale * f` and
`𝒞 → I`, where `f` solves the equal-volume problem for `-⟨site r, y⟩`. For the paper's
normalised monomial costs, `scale = 2/n` and `b = 2/n`, with the formal sequence parameter
`t_n = k(-log|τ_n|)`. At scale `t_n = -log|τ_n|`, use `scale = b = 2k/n`. No identification
`A = B`, uniform source measure, or polytope symmetry is assumed. `Laguerre/CostTransform` proves
the matching identities for cells, volumes, envelopes and margins. The simplex facet rule, site
counts, existence proof and explicit weights remain specialisations; polarity alone does not
supply the geometric hypotheses.

Complete intersections (Section 6) whose blocks have unequal sizes add site-dependent
constants to the costs. The identities `Laguerre.cell_add_site`, `envelope_add_site`,
`margin_add_site` and `cellVolumes_add_site` check that adding `d_r` to a cost is absorbed by
subtracting `d_r` from its weight, before restoring the common normalisation.

The same cost-transform file checks changes of source coordinates. Composing costs with a
measurable map pulls the cells back; pushing the source measure forward preserves cell
volumes and null overlaps. The map need not be injective or surjective. This is why a
coordinate change must carry the measure with it.

`Balanced/Backreaction` proves the finite geometric remainder identity and a uniform
bound for a bounded complex factor in a normalised Gram integral. A remainder factor
`b^(L+1)` with `|b| ≤ ε` contributes at most `ε^(L+1)`. The operator-norm reduction from
the Hermitian matrix, phase-sensitive remainder estimates, and the nonvanishing of a
leading residue are not formalised; matrix orthogonality supplies no rate for them.

`Balanced/Overlap` retains the absolute overlap in that remainder bound. An actual
pointwise section decomposition bounds the overlap by the corresponding product of Gram
diagonals, using Hölder and full balance. The single-section case gives
`N ∫ sqrt(a_r a_s) ≤ G_cc / sqrt(G_rr G_ss)` when `|s_r s_s| ≤ |s_c|²`.
The headline `tendsto_scaled_normalized_gram_remainder` proves that a fixed-order remainder
is negligible at the complex amplitude scale `t^p exp(Jt)` if the overlap is at most
`C_A t^(-a) exp(-Jt)`, the perturbation is at most `C_ε t^(-s)`, and
`p < a + s(L+1)`. The source spaces may vary along the sequence. The sharp overlap
prefactor, perturbation rate, identification with an actual matrix expansion, and nonzero
coefficient of the retained phase integrals remain application inputs.
The same module proves a bound directly in units of a dominating section's diagonal:
if `|s_a s_b| ≤ |s_h|²`, a factor of norm at most `ε` changes the Gram integral divided
by `G_hh` by at most `ε`. This avoids a sharp target-diagonal prefactor assumption
when an exponential perturbation bound is available.

`Balanced/PhaseKernel` proves that the compact transverse kernel is positive and
strictly decreasing, including its exact value at parameter `1/2`. Its antipodal
pairing lemma makes each nontrivial paired phase contribution negative. Given a
measurable angular profile with the binomial limit and majorant, the theorem
`tendsto_quartic_midpoint_source` proves the strictly negative coefficient `-N/8`.
The angular profile and its limit are hypotheses, and no Gram asymptotic for an actual family
follows without further estimates that are not formalised.

`Balanced/Ray` proves the conditional complex ray law. Its headline
`ray_asymptotics_of_compensated_identity` starts from the full balanced equation, converging
diagonal weights, measurable error factors, a compensated polynomial numerator identity,
and pointwise Hölder certificates with positive limiting gaps. It derives integrability and
the exact Gram identity, then proves
`|G_ba/(G_aa τ^m) - p| ≤ C exp(-δt)` eventually, with `C = ∑ |c_j|`, convergence of that
complex quotient to `p`, and correlation exponent `m - (f_a-f_b)/2` for `p ≠ 0`.
The result retains arbitrary complex phases and allows the reference section to vanish on
sets of positive source measure. It is a fixed finite-basis statement along sequences;
polynomial identities, exponent-lattice certificates and the geometric diagonal limits
must be supplied for an application. For a block ray, `p` is the leading coefficient of
`P_d^m`, so it equals `([z_j^d]P_d)^m`. Here `t = -log|τ|` and `f` is the limit of
`log G_rr/t`; substitute `k f` when using the paper's degree-normalised weights.

Deferred: two declarations in `EqualVolume/HardVolumes.lean`, on the derivative of the cell
volumes in the weights (not in the paper).

Checks:
- `lake build` reports 2 `sorry` warnings and nothing else.
- Mathlib's default `#lint` is clean.
- `lake build Sanity` passes.

From the repository root, `make lean` enforces the first and third of these and audits the
axioms of every declaration: only `propext`, `Classical.choice` and `Quot.sound`, plus `sorryAx`
for exactly the declarations listed in `deferred.json`. `make certify` runs Lean's Comparator on
the statements in `Verification/Challenge.lean`, which restates the general Laguerre and
Section 4 results without importing this library.

To list the remaining leaves: `grep -rn -B3 "^  sorry" Posture`.

## Building

```bash
lake exe cache get   # prebuilt Mathlib (once)
lake build           # the library
lake build Sanity    # evaluates the site count (2.2) against the posture package
```

Toolchain and Mathlib are pinned to `v4.35.0` (`lean-toolchain`, `lakefile.toml`). The
`.lake/` directory is ignored by git.

## Layout

| Directory | Contents |
|---|---|
| `Posture/Laguerre/` | General theory for finitely many continuous costs on any topological measure space: cells, the comparison principle, the dual functional and the uniqueness of its maximiser, the weighted Laplacian. Written so it could be upstreamed to Mathlib. |
| `Posture/Simplex/` | The simplex boundary `B` as a compact metric space, the allowed sites, the costs `2α·y`, the permutation actions, the affine charts of the facets, and the measure classes with the concrete uniform measure. |
| `Posture/EqualVolume/` | Section 2 of the paper, Lemma 2.1 to Example 2.8, with further results on the cells that are not in the paper. |
| `Posture/Balanced/` | Section 4 for an abstract basis: soft cells and correlation bounds (Lemma 4.1), concentration (Lemma 3.3), rigidity, convergence of the Gram exponents and correlation matrices, and the tropical limit of finite sums of exponentials. |
| `Sanity.lean` | `#guard` checks that `sites` has the size given by (2.2) and by `posture`. |
| `Verification/Challenge.lean` | Trusted statements for the Comparator. Imports Mathlib only; its `sorry` proofs are specification holes. Not a default target, never imported by the library. |
| `tooling/` | The axiom audit script, a statement-only printout of the headline results (`lake env lean tooling/Statements.lean`), and a small goal fixture for editor tooling. Not library targets. |

## Design

- **Measure hypotheses are typeclasses.** Each theorem assumes only what its proof uses:
  - `IsFiniteMeasure ν`;
  - `ν.IsOpenPosMeasure` (full support);
  - `SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν` (S_n-invariance);
  - `FacetHyperplaneNull ν` (hyperplane sections of facets are null).

  For example, Comparison (Prop 2.3) needs only the first two, plus connectedness of `B`. The
  concrete `uniformMeasure ι` is the normalised `(n−2)`-dimensional Hausdorff measure on `B`;
  it has all four properties.
- **Facets are handled through a bi-Lipschitz chart, not an exact one** (`Simplex/FacetChart`).
  Forgetting two coordinates maps `A_i = {y_i = 0, ∑ y = 1}` onto `ℝ^(n-2)`; the projection is
  `1`-Lipschitz and the chart `n`-Lipschitz for the sup norms. So on a facet the Hausdorff
  measure lies between the Lebesgue measure of the projection and `n^(n-2)` times it. This gives
  finiteness, full support and null hyperplane sections. The exact facet mass `1/n` comes from
  permutation symmetry instead, and the scaled facets from `hausdorffMeasure_homothety_image`.
- **Standing assumptions are instances:** `[Fact (3 ≤ Fintype.card ι)]` (n ≥ 3) and, where
  needed, `[NeZero k]` (k ≥ 1). The index type is a general `Fintype ι` with n = `card ι`.
- **Volumes are real numbers** (`ν.real`). The target volume is `ν(B)/N`, so any finite
  measure works and rescaling does not matter (`isEqualVolume_smul_iff`).
- **"Dimension ≤ d − 2" is stated without dimension theory:** the set lies on finitely many
  affine subspaces `P` with `finrank P.direction + 4 ≤ n`.
- `eqVolWeights ν` is the solution normalised by `min f = 0`.
- **Permutations act on `B` through an `IsIsometricSMul` instance.** Mathlib then supplies
  continuity, and `hausdorffMeasure_smul` gives invariance of `uniformMeasure` in one line.
- **Glue lemmas carry Mathlib's tools to our objects**, so that proofs stay short:
  - `wcostAffine` turns costs into affine maps for `FacetHyperplaneNull`;
  - `cellVolumes_cost` relates `Laguerre.cellVolumes` to `lagCell`;
  - `@[simp]` membership and coordinate lemmas cover facets, vertices and the permutation
    actions;
  - `eqVolWeights_spec` packages the defining property of the normalised weights.

## Paper → Lean

| Paper | Lean |
|---|---|
| (2.1), (2.2) | `sites`, `Site`, `card_sites` |
| `B = ∂Δ`, `F_i`, `ν`, `ν(F_i) = 1/n` | `simplexBoundary`, `intrinsicFrontier_simplex`, `SimplexBoundary`, `SimplexBoundary.facet`, `uniformMeasure`, `uniformMeasure_facet` |
| (2.3), (2.4) | `cost`, `wcost`, `lagCell`, `Laguerre.envelope`, `Laguerre.cell`, `Laguerre.margin` |
| (2.5) | `IsEqualVolume` |
| Lemma 2.1 (facet rule) | `Site.IsSymmetric.mul_sub_nonpos`, `.exists_mem_facet_forall_le`, `.forall_le_of_mem_facetInterior`, `.pos_of_mem_facetInterior`, `.nullTies` |
| Proof of Lemma 2.1(iii): a cost difference that is constant on a facet | `exists_const_on_facet_iff_eq_smul_ray`, `two_mul_sum_ray_mul`, `exists_const_on_facet_iff`, `apply_eq_zero_of_eq_add_ray` |
| (2.8), (2.9) | `dualE`, `Laguerre.dual`, `Laguerre.hasDerivWithinAt_dual_sub_single`, `Laguerre.le_cellVolumes_of_isMaxOn` |
| Prop 2.2 (existence) | `exists_isSymmetric_isMaxOn_dualE`, `Site.IsSymmetric.isEqualVolume_of_isMaxOn` (general form: `Laguerre.exists_isMaxOn_dual_of_smul_invariant`) |
| Prop 2.3 (comparison) | `IsEqualVolume.exists_eq_add_const_of_le` (general form: `Laguerre.exists_eq_add_const_of_le_cellVolumes`) |
| Uniqueness of the dual maximiser, after Prop 2.3 | `Laguerre.exists_eq_add_const_of_isMaxOn`, `Laguerre.smul_eq_of_isMaxOn` |
| Thm 2.4 | `exists_isEqualVolume`, `IsEqualVolume.exists_eq_add_const`, `isEqualVolume_iff_isMaxOn_dualE`, `IsEqualVolume.nullTies`, `eqVolWeights` |
| (2.14) | `isSymmetric_eqVolWeights` |
| Lemma 2.5 (facet pieces), the volume (2.15) | `measureReal_lagCell_inter_facet` |
| Lemma 2.6 (convexity), the key step: no cost lies above a convex combination of two others | `IsEqualVolume.not_forall_le_wcost` |
| Prop 2.7 (balancing) | `eqVolWeights_lt_of_add_single`, `eqVolWeights_eq_zero_iff`, `forall_eqVolWeights_le_iff` |
| Ex 2.8 (degree two) | `eqVolWeights_two_eq_zero`, `lagCell_eqVolWeights_two`, `uniformMeasure_real_scaledFacet`, `eqVolWeights_uniformMeasure_two`, `eqVolWeights_uniformMeasure_two_of_card_eq_four` |
| Lemma 3.3 (concentration) | `Balanced.limsup_lintegral_le_measure_zeroSet` |
| Lemma 4.1 (soft-cell and correlation bounds), in any basis | `Balanced.normSq_le_mul_re_dotProduct`, `Balanced.softCell_le_one`, `Balanced.softCells_of_sizes` |
| (4.6) and (4.10), from the full balanced equation | `Balanced.integral_softCell_eq_inv_card`, `Balanced.lintegral_softCell_eq_inv_card`, `Balanced.norm_correlationMatrix_le`, `Balanced.enorm_correlationMatrix_le` |
| Lemma 4.2 (bounded spread) | `Balanced.exists_eventually_le` |
| Thm 4.3 (subsequential rigidity) | `Balanced.le_measure_cell`, `Balanced.eq_of_tendsto`; correlations: `Balanced.tendsto_lintegral_softCell_overlap`, `Balanced.tendsto_correlationMatrix_of_softCells` |
| Thm 4.5 (fixed-degree limit), Gram exponents | `Balanced.tendsto_of_eventually_le`, `Balanced.tendsto_of_softCells`; the step from `G` to `H` via (4.8): `Balanced.tendsto_neg_log_mul_div` |
| Section 4, Gram exponents and correlations from section sizes and full balance | `Balanced.tendsto_weights_and_correlationMatrix_of_sizes` |
| (5.11) and separate site and skeleton spaces | `Laguerre.cell_mul_add_common`, `Laguerre.envelope_mul_add_common`, `Laguerre.margin_mul_add_common`, `Laguerre.cellVolumes_mul_add_common`; `Balanced.tendsto_weights_and_correlationMatrix_of_pairing_sizes` |

Further results, not in the paper:

| Result | Lean |
|---|---|
| Gram exponents from section sizes off thin sets and null ties | `Balanced.tendsto_of_sizes` |
| Monomial exponents from a basis of sections with known sizes | `Balanced.tendsto_neg_log_sum_exp_div` |
| Distinct facet costs | `IsEqualVolume.exists_mem_facet_wcost_ne` (stable version: `.eventually_exists_mem_facet_wcost_ne`, `.eventually_nullTies`) |
| Intersections of cells in a facet interior | `exists_affineSubspaces_of_facetInterior`; the core step is `linearIndependent_of_mem_facetInterior` |
| Fold pairs on a ridge | `exists_foldPair`, `wcost_sub_wcost_swap`, `exists_affineSubspaces_of_ridgeInterior` |
| Derivative of the cell volumes (deferred) | `exists_weightedLaplacian_isBigO_cellVolumes`, `exists_hasFDerivAt_cellVolumes`, with `Laguerre.weightedLaplacian` and its lemmas |
| Existence for the uniform measure without a symmetric maximiser, every degree | `SourceProjection.exists_isEqualVolume_uniform_sourceProjection`, `SourceProjection.nullTies_of_isMaxOn_uniform_sourceProjection` |
| Exact volume enclosure of every anchored optimiser | `Laguerre.bounds_of_isMaxOn_of_volume_barriers`, `Laguerre.strict_bounds_of_isMaxOn_of_volume_barriers` |
| Sufficient certificate for two cost families to have the same cells | `Laguerre.MinPlus.exists_cellVolumes_eq_of_volume_barriers` |
| Exposed contraction and zero-capacity endpoint exclusion | `Laguerre.isMaxOn_merged_of_isMaxOn_wall`, `Laguerre.weight_sub_lt_of_isMaxOn_of_reduced_volume_barriers` |
| Abstract normal-form criterion for null ties and its direct certificate | `Laguerre.nullTies_iff_strictNormalForm_of_isMaxOn`, `Laguerre.nullTies_of_isMaxOn_of_normalForm_volume_barriers`; monomial formulas, face-level nullity and volumes are hypotheses |
| Necessary source-face capacity and failure of null optimal overlaps | `Laguerre.measure_face_le_sum_fixed_targets_of_nullTies_of_isMaxOn`, `Laguerre.not_nullTies_of_normalForm_capacity`; fixed-label counts and geometric measures are hypotheses |
| Off-diagonal Gram entries: Hölder domination and decay below a Jensen gap | `Balanced.lintegral_mul_softCell_le`, `Balanced.eventually_lintegral_mul_softCell_le_exp`; pointwise: `Balanced.mul_softCell_le_prod` |
| Absolute overlap and finite-order feedback | `Balanced.card_integral_sqrt_mul_softCell_le_of_domination`, `Balanced.card_integral_sqrt_mul_softCell_le_of_single_site`, `Balanced.norm_card_integral_pow_mul_normalized_gram_le_overlap`, `Balanced.norm_card_integral_pow_normalized_gram_le_of_domination`, `Balanced.tendsto_scaled_normalized_gram_remainder` |
| Reduced midpoint phase kernel and conditional source coefficient | `Balanced.strictAntiOn_transverseKernel`, `Balanced.transverseKernel_pair_neg`, `Balanced.transverseKernel_one_half`, `Balanced.tendsto_integral_of_binomial_phase_profile`, `Balanced.tendsto_quartic_midpoint_source` |
| The gap at pure powers and the corner decomposition | `sum_mul_eqVolWeights_lt`, `eqVolWeights_lt_of_isPurePower`; `cornerWeight_pos`, `cornerCoeff_nonneg`, `cornerWeight_add_sum_cornerCoeff`, `cornerWeight_mul_add_cornerCoeff` |

All names are in the `Posture` namespace.
