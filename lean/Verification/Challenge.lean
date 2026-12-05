import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.MeanInequalities
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Order.Filter.ENNReal
import Mathlib.Order.Filter.Extr
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Lattice

/-!
# Trusted statement contract for the headline results

This module imports Mathlib and never the `Posture` implementation. `make certify` runs
`lake comparator`, which checks that each theorem below is stated identically in `Posture`,
that every definition its statement depends on is identical there, that the implementation's
proof uses no axiom beyond `propext`, `Classical.choice` and `Quot.sound`, and that the kernel
accepts it.

Review the definitions and statements here against the paper independently of the proofs: this
file is what the check means. The `sorry` proofs are intentional specification holes, not
claimed results. This library is excluded from the default build. Do not import it into
`Posture`, and do not change it to make a failing proof pass.

The definitions are copied verbatim from the files named in each section, with the same
`variable` contexts, so that they elaborate to the same terms.

## Scope

General layer, for finitely many continuous costs on a topological measure space:

* `Laguerre.exists_eq_add_const_of_le_cellVolumes`: the comparison principle (Proposition 2.3).
* `Laguerre.exists_isMaxOn_dual_of_smul_invariant`: an invariant maximiser of the dual functional
  exists (the general form of Proposition 2.2).
* `Laguerre.exists_eq_add_const_of_isMaxOn`: two maximisers differ by a constant, as noted
  after Proposition 2.3.
* `Laguerre.smul_eq_of_isMaxOn`: every maximiser is invariant under the symmetries.

Section 4 for an abstract basis:

* `Balanced.tendsto_of_sizes`: the limit of the Gram exponents from section sizes.
* `Balanced.tendsto_neg_log_sum_exp_div`: the tropical limit of finite sums of exponentials.
* `Balanced.lintegral_mul_softCell_le`, `Balanced.eventually_lintegral_mul_softCell_le_exp`:
  Hölder domination for soft cells, and exponential decay below a Jensen gap.

Not covered: the statements on the simplex boundary (Section 2 for the sites `𝒜_k`, the uniform
measure and the K3 value). They are checked by the build and the axiom audit of `make lean`.
-/

/-! ### `Posture/Laguerre/Basic.lean` -/

section LaguerreBasic

open MeasureTheory Set Filter
open scoped Topology

namespace Posture.Laguerre

variable {X A : Type*}

/-- The lower envelope `L^v(x) = min_a (c a x + v a)` of the weighted costs. For an empty
family of sites this is the junk value `0`. -/
noncomputable def envelope (c : A → X → ℝ) (v : A → ℝ) (x : X) : ℝ :=
  ⨅ a, c a x + v a

/-- The closed Laguerre cell of the site `a`: the points where the weighted cost of `a` is
minimal among all sites, ties included. -/
def cell (c : A → X → ℝ) (v : A → ℝ) (a : A) : Set X :=
  {x | ∀ b, c a x + v a ≤ c b x + v b}

/-- The vector of cell volumes `a ↦ μ(cell c v a)`, as real numbers. -/
noncomputable def cellVolumes [MeasurableSpace X] (μ : Measure X) (c : A → X → ℝ)
    (v : A → ℝ) : A → ℝ :=
  fun a ↦ μ.real (cell c v a)

end Posture.Laguerre

end LaguerreBasic

/-! ### `Posture/Laguerre/Comparison.lean` -/

section LaguerreComparison

open MeasureTheory Set

namespace Posture.Laguerre

variable {X A : Type*} [Finite A] [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ}

variable [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- **Comparison principle** (Proposition 2.3 of the paper, for arbitrary positive target masses).
Suppose the closed cells of `f` have volumes `m a > 0`, and the closed cells of `v` have
volumes at least `m a`. Then `v` and `f` differ by a constant. -/
theorem exists_eq_add_const_of_le_cellVolumes (hc : ∀ a, Continuous (c a)) {m f v : A → ℝ}
    (hm : ∀ a, 0 < m a) (hf : ∀ a, cellVolumes μ c f a = m a)
    (hv : ∀ a, m a ≤ cellVolumes μ c v a) : ∃ t : ℝ, v = fun a ↦ f a + t := by
  sorry

end Posture.Laguerre

end LaguerreComparison

/-! ### `Posture/Laguerre/Dual.lean` -/

section LaguerreDual

open MeasureTheory Set Filter
open scoped Topology

namespace Posture.Laguerre

variable {X A : Type*} [Fintype A]

/-- The semi-discrete Kantorovich dual functional `𝓔(v) = ∫ L^v dμ - ∑_a m_a v_a` for the source
`μ`, the costs `c` and the target masses `m` (equation (2.8) in the paper). -/
noncomputable def dual [MeasurableSpace X] (μ : Measure X) (c : A → X → ℝ) (m : A → ℝ)
    (v : A → ℝ) : ℝ :=
  ∫ x, envelope c v x ∂μ - ∑ a, m a * v a

section Compact

variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ} {m : A → ℝ}

section Group

variable {G : Type*} [Group G] [MulAction G A] [MulAction G X]

/-- **Invariant maximisers.** Let a finite group act on the sites and measurably on the space,
preserving the costs, the measure and the target masses. Then the dual functional has a
maximiser that is invariant under the action. This is the averaging step of Proposition 2.2 of
the paper, which uses the coordinate permutations. -/
theorem exists_isMaxOn_dual_of_smul_invariant [Finite G] [MeasurableConstSMul G X]
    [SMulInvariantMeasure G X μ] [Nonempty A] (hc : ∀ a, Continuous (c a))
    (hcG : ∀ (g : G) (a : A) (x : X), c (g • a) (g • x) = c a x)
    (hmG : ∀ (g : G) (a : A), m (g • a) = m a) (hm : ∀ a, 0 < m a)
    (hsum : ∑ a, m a = μ.real univ) :
    ∃ v : A → ℝ, (∀ (g : G) (a : A), v (g • a) = v a) ∧ IsMaxOn (dual μ c m) univ v := by
  sorry

end Group

end Compact

end Posture.Laguerre

end LaguerreDual

/-! ### `Posture/Laguerre/Uniqueness.lean` -/

section LaguerreUniqueness

open MeasureTheory Set Filter

namespace Posture.Laguerre

variable {X A : Type*} [Fintype A] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ} {m : A → ℝ}
  {v w : A → ℝ}

variable [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- **Uniqueness of the dual maximiser.** On a compact connected space with a finite measure of
full support, two maximisers of the dual functional differ by a constant, for continuous costs
and positive target masses. No hypothesis on ties is needed. This is Example 3 of Staudt,
Hundrieser and Munk, proved here by the steps of the comparison principle. -/
theorem exists_eq_add_const_of_isMaxOn (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a)
    (hv : IsMaxOn (dual μ c m) univ v) (hw : IsMaxOn (dual μ c m) univ w) :
    ∃ t : ℝ, v = fun a ↦ w a + t := by
  sorry

variable {G : Type*} [Group G] [MulAction G A] [MulAction G X] [MeasurableConstSMul G X]
  [SMulInvariantMeasure G X μ]

/-- **Symmetry of the maximiser.** Let a group act on the sites and measurably on the space,
preserving the costs, the measure and the target masses. Then every maximiser of the dual
functional is invariant. The group need not be finite: the translate of a maximiser is a
maximiser, hence differs from it by a constant, and the constant is zero because translation
permutes the weights. -/
theorem smul_eq_of_isMaxOn (hc : ∀ a, Continuous (c a))
    (hcG : ∀ (g : G) (a : A) (x : X), c (g • a) (g • x) = c a x)
    (hmG : ∀ (g : G) (a : A), m (g • a) = m a) (hm : ∀ a, 0 < m a)
    (hv : IsMaxOn (dual μ c m) univ v) (g : G) (a : A) : v (g • a) = v a := by
  sorry

end Posture.Laguerre

end LaguerreUniqueness

/-! ### `Posture/Balanced/Concentration.lean` -/

section BalancedConcentration

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Posture.Balanced

variable {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {η : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (η n)] {y : ∀ n, Ω n → V} {μs : ℕ → ProbabilityMeasure V}
  {μ : ProbabilityMeasure V} {t : ℕ → ℝ} {q : V → ℝ} {qs : ℕ → V → ℝ} {a : ∀ n, Ω n → ℝ≥0∞}
  {E : ∀ n, Set (Ω n)}

omit [∀ n, IsProbabilityMeasure (η n)] in
/-- **The setting of Section 4.** Probability spaces `(Ω n, η n)` with measurable maps
`y n : Ω n → V`, whose image measures `μs n` converge weakly to `μ`, along parameters `t n → ∞`.
In the paper these are `X_τ`, the balancing measure, the logarithmic map, `λ_τ → ν` and
`t = -log|τ|`. -/
structure LimitSetting (η : ∀ n, Measure (Ω n)) (y : ∀ n, Ω n → V)
    (μs : ℕ → ProbabilityMeasure V) (μ : ProbabilityMeasure V) (t : ℕ → ℝ) : Prop where
  measurable : ∀ n, Measurable (y n)
  map_eq : ∀ n, (μs n : Measure V) = (η n).map (y n)
  tendsto : Tendsto μs atTop (𝓝 μ)
  tendsto_atTop : Tendsto t atTop atTop

end Posture.Balanced

end BalancedConcentration

/-! ### `Posture/Balanced/Rigidity.lean` -/

section BalancedRigidity

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal

namespace Posture.Balanced

open Laguerre

variable {V R : Type*} [Nonempty R] {c : R → V → ℝ}

section Structures

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- `B` is a compact connected support of `ν`: a compact, measurable, preconnected set that
carries all the mass of `ν`, on which `ν` has full support. -/
structure CompactConnectedSupport [TopologicalSpace V] [MeasurableSpace V] (ν : Measure V)
    (B : Set V) : Prop where
  isCompact : IsCompact B
  measurableSet : MeasurableSet B
  isPreconnected : IsPreconnected B
  measure_compl : ν Bᶜ = 0
  measure_ne_zero : ∀ U, IsOpen U → (U ∩ B).Nonempty → ν U ≠ 0

end Structures

end Posture.Balanced

end BalancedRigidity

/-! ### `Posture/Balanced/Sizes.lean` -/

section BalancedSizes

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

open Laguerre

section CauchySchwarz

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- The soft cell `|s_r|² / (G_rr · s†G⁻¹s)` of the site `r`: the paper's `u_r R`. -/
noncomputable def softCell (G : Matrix n n ℂ) (s : n → ℂ) (r : n) : ℝ :=
  Complex.normSq (s r) / ((G r r).re * (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re)

end CauchySchwarz

section Sizes

variable {V R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] {c : R → V → ℝ}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {η : ∀ n, Measure (Ω n)} {y : ∀ n, Ω n → V}
  {t ε : ℕ → ℝ} {E : ∀ n, Set (Ω n)} {G : ℕ → Matrix R R ℂ} {s : ∀ n, Ω n → R → ℂ}
  {θ : ℕ → R → ℝ}

/-- **Limit of the Gram exponents from section sizes**, under these hypotheses: the setting of
Section 4 with a compact connected support `B`; a basis whose Gram matrices `G n` (positive
definite, with the diagonal of the balanced equation) define exponents `θ` with `min θ = 0`;
upper and lower bounds on the section sizes off thin sets; and weights `f` whose closed cells
all have volume `1/N`, with `min f = 0`. Then `θ n → f`. -/
theorem tendsto_of_sizes [PseudoMetricSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [∀ n, IsProbabilityMeasure (η n)] {μs : ℕ → ProbabilityMeasure V} {μ : ProbabilityMeasure V}
    {B : Set V} (hS : LimitSetting η y μs μ t) (hc : ∀ r, Continuous (c r))
    (hB : CompactConnectedSupport (μ : Measure V) B) (hG : ∀ n, (G n).PosDef)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (hθ0 : ∀ n, univ.inf' univ_nonempty (θ n) = 0) (hε : Tendsto ε atTop (𝓝 0))
    (hE : ∀ n, MeasurableSet (E n)) (hEη : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0))
    (hup : ∀ n r, ∀ ω ∉ E n,
      Complex.normSq (s n ω r) ≤ Real.exp (-(t n * (c r (y n ω) - ε n))))
    (hlow : ∀ n r, ∀ ω ∉ E n,
      Real.exp (-(t n * (c r (y n ω) + ε n))) ≤ Complex.normSq (s n ω r))
    (hbal : ∀ r n, ∫⁻ ω, ENNReal.ofReal (softCell (G n) (s n ω) r) ∂η n =
      (Fintype.card R : ℝ≥0∞)⁻¹)
    {f : R → ℝ} (hf : ∀ r, (μ : Measure V).real (cell c f r) = (Fintype.card R : ℝ)⁻¹)
    (hf0 : univ.inf' univ_nonempty f = 0) : Tendsto θ atTop (𝓝 f) := by
  sorry

end Sizes

end Posture.Balanced

end BalancedSizes

/-! ### `Posture/Balanced/Domination.lean` -/

section BalancedDomination

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

section Integral

variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] {Ω : Type*} [MeasurableSpace Ω]
  {η : Measure Ω} {G : Matrix R R ℂ} {s : Ω → R → ℂ} {w : R → ℝ}

/-- **Hölder domination** for one Gram matrix. Let `b ≥ 0` satisfy
`b · |s_α|² ≤ ∏_r |s_r|^{2 w_r}` pointwise, for weights `w ≥ 0` with `∑ w = 1`. Then the mean of
`b` in the probability measure `N a_α dη` is at most `∏_r (G_rr / G_αα)^{w_r}`. -/
theorem lintegral_mul_softCell_le (hG : G.PosDef)
    (hmeas : ∀ r, AEMeasurable (fun ω ↦ ENNReal.ofReal (softCell G (s ω) r)) η)
    (hbal : ∀ r, ∫⁻ ω, ENNReal.ofReal (softCell G (s ω) r) ∂η = (Fintype.card R : ℝ≥0∞)⁻¹)
    (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) {α : R} {b : Ω → ℝ}
    (hb : ∀ ω, b ω * Complex.normSq (s ω α) ≤ ∏ r, Complex.normSq (s ω r) ^ w r) :
    Fintype.card R * ∫⁻ ω, ENNReal.ofReal (b ω * softCell G (s ω) α) ∂η ≤
      ENNReal.ofReal (∏ r, ((G r r).re / (G α α).re) ^ w r) := by
  sorry

end Integral

section Limit

variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] {Ω : ℕ → Type*}
  [∀ n, MeasurableSpace (Ω n)] {η : ∀ n, Measure (Ω n)} {G : ℕ → Matrix R R ℂ}
  {s : ∀ n, Ω n → R → ℂ} {t : ℕ → ℝ} {θ : ℕ → R → ℝ} {f w : R → ℝ}

/-- **Exponential decay below the Jensen gap.** Let the Gram matrices `G n` have diagonal
`exp(t_n θ_r)` with `t_n → ∞` and `θ n → f`, and satisfy the diagonal of the balanced equation.
Let `w ≥ 0`, `∑ w = 1`, be weights with a Jensen gap `f_α - ∑_r w_r f_r > δ`. If
`b_n · |s_α|² ≤ ∏_r |s_r|^{2 w_r}` pointwise, then eventually the mean of `b_n` in the probability
measure `N a_α dη_n` is at most `exp(-t_n δ)`. -/
theorem eventually_lintegral_mul_softCell_le_exp (hG : ∀ n, (G n).PosDef)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (hmeas : ∀ n r, AEMeasurable (fun ω ↦ ENNReal.ofReal (softCell (G n) (s n ω) r)) (η n))
    (hbal : ∀ r n, ∫⁻ ω, ENNReal.ofReal (softCell (G n) (s n ω) r) ∂η n =
      (Fintype.card R : ℝ≥0∞)⁻¹)
    (ht : Tendsto t atTop atTop) (hlim : Tendsto θ atTop (𝓝 f))
    (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) {α : R} {δ : ℝ}
    (hδ : δ < f α - ∑ r, w r * f r) {b : ∀ n, Ω n → ℝ}
    (hb : ∀ n ω, b n ω * Complex.normSq (s n ω α) ≤ ∏ r, Complex.normSq (s n ω r) ^ w r) :
    ∀ᶠ n in atTop,
      Fintype.card R * ∫⁻ ω, ENNReal.ofReal (b n ω * softCell (G n) (s n ω) α) ∂η n ≤
        ENNReal.ofReal (Real.exp (-(t n * δ))) := by
  sorry

end Limit

end Posture.Balanced

end BalancedDomination

/-! ### `Posture/Balanced/TropicalLimit.lean` -/

section BalancedTropicalLimit

open Filter Topology Finset

namespace Posture.Balanced

variable {R : Type*} [Fintype R] [Nonempty R]

/-- **Tropical limit.** If `x r t → x₀ r` for each of finitely many `r`, then
`-(1/t) log ∑_r exp(-t x r t) → min_r x₀ r` as `t → ∞`. -/
theorem tendsto_neg_log_sum_exp_div {x : R → ℝ → ℝ} {x₀ : R → ℝ}
    (hx : ∀ r, Tendsto (x r) atTop (𝓝 (x₀ r))) :
    Tendsto (fun t ↦ -Real.log (∑ r, Real.exp (-t * x r t)) / t) atTop
      (𝓝 (univ.inf' univ_nonempty x₀)) := by
  sorry

end Posture.Balanced

end BalancedTropicalLimit
