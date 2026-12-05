import Posture.Laguerre.Basic
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Function
import Mathlib.MeasureTheory.Function.LocallyIntegrable
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Order.Filter.Extr

/-!
# The semi-discrete dual functional

For a source measure `μ` on `X`, continuous costs `c : A → X → ℝ` and target masses
`m : A → ℝ`, the semi-discrete Kantorovich dual functional is
`𝓔(v) = ∫ L^v dμ - ∑_a m_a v_a`, where `L^v` is the lower envelope of the weighted costs. It
is concave, and lowering one weight `v_a` changes it at the one-sided rate `m_a - μ(𝕃^v_a)`.
So at a maximiser every closed cell has volume at least `m_a`. On a compact space a maximiser
exists. If a finite group acts compatibly on the sites and on the space, an invariant maximiser
exists.

The one-sided rate comes from an exact formula: lowering `v_a` by `ε ≥ 0` lowers the envelope by
`max (ε - h_a) 0` (`Posture.Laguerre.envelope_sub_single`), so
`𝓔(v - ε e_a) - 𝓔(v) = ε m_a - ∫ max (ε - h_a) 0`, and dominated convergence gives
`∫ max (ε - h_a) 0 / ε → μ{h_a = 0} = μ(𝕃^v_a)`.

## Main definitions

* `Posture.Laguerre.dual μ c m`: the dual functional `𝓔` (equation (2.8) in the paper).

## Main statements

* `Posture.Laguerre.hasDerivWithinAt_dual_sub_single`: the one-sided derivative
  (equation (2.9)).
* `Posture.Laguerre.le_cellVolumes_of_isMaxOn`: at a maximiser, every cell has volume at
  least its target mass.
* `Posture.Laguerre.exists_isMaxOn_dual`: a maximiser exists.
* `Posture.Laguerre.exists_isMaxOn_dual_of_smul_invariant`: an invariant maximiser exists.

## References

* P. Berglund, T. Hübsch, V. Jejjala, V. Mirjanić, C. Mishra, *Balanced metric potentials at
  the large complex structure limit*, Section 2.2 and Proposition 2.2.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Posture.Laguerre

variable {X A : Type*} [Fintype A]

/-- The semi-discrete Kantorovich dual functional `𝓔(v) = ∫ L^v dμ - ∑_a m_a v_a` for the source
`μ`, the costs `c` and the target masses `m` (equation (2.8) in the paper). -/
noncomputable def dual [MeasurableSpace X] (μ : Measure X) (c : A → X → ℝ) (m : A → ℝ)
    (v : A → ℝ) : ℝ :=
  ∫ x, envelope c v x ∂μ - ∑ a, m a * v a

/-- If `x ≤ y` termwise and `∑ y ≤ ∑ x`, then `x = y`. -/
theorem eq_of_forall_le_of_sum_le {x y : A → ℝ} (h : ∀ a, x a ≤ y a)
    (hs : ∑ a, y a ≤ ∑ a, x a) (a : A) : x a = y a := by
  by_contra hne
  exact (Finset.sum_lt_sum (fun b _ ↦ h b) ⟨a, Finset.mem_univ a, (h a).lt_of_ne hne⟩).not_ge hs

omit [Fintype A] in
/-- The envelope is concave in the weights: it is an infimum of affine functions of `v`. -/
theorem concaveOn_envelope [Finite A] {c : A → X → ℝ} (x : X) :
    ConcaveOn ℝ univ fun v : A → ℝ ↦ envelope c v x := by
  refine ⟨convex_univ, fun v _ w _ s t hs ht hst ↦ ?_⟩
  cases isEmpty_or_nonempty A
  · simp [envelope]
  refine le_ciInf fun a ↦ ?_
  have h1 := mul_le_mul_of_nonneg_left (envelope_le (c := c) (v := v) a x) hs
  have h2 := mul_le_mul_of_nonneg_left (envelope_le (c := c) (v := w) a x) ht
  have h3 : c a x = s * c a x + t * c a x := by rw [← add_mul, hst, one_mul]
  simp only [smul_eq_mul, Pi.add_apply, Pi.smul_apply]
  linarith

/-- The weights `v ≥ 0` with a zero entry and `‖v‖ ≤ R` form a compact set. -/
theorem isCompact_setOf_nonneg_exists_eq_zero_norm_le (R : ℝ) :
    IsCompact {v : A → ℝ | (∀ a, 0 ≤ v a) ∧ (∃ a₀, v a₀ = 0) ∧ ‖v‖ ≤ R} := by
  have hc1 : IsClosed (⋂ a, {v : A → ℝ | 0 ≤ v a}) :=
    isClosed_iInter fun a ↦ isClosed_le continuous_const (continuous_apply a)
  have hc2 : IsClosed (⋃ a, {v : A → ℝ | v a = 0}) :=
    isClosed_iUnion_of_finite fun a ↦ isClosed_eq (continuous_apply a) continuous_const
  have hc3 : IsClosed {v : A → ℝ | ‖v‖ ≤ R} := isClosed_le continuous_norm continuous_const
  have hS : {v : A → ℝ | (∀ a, 0 ≤ v a) ∧ (∃ a₀, v a₀ = 0) ∧ ‖v‖ ≤ R} =
      (⋂ a, {v : A → ℝ | 0 ≤ v a}) ∩ ((⋃ a, {v : A → ℝ | v a = 0}) ∩ {v | ‖v‖ ≤ R}) := by
    ext v
    simp
  rw [hS]
  exact Metric.isCompact_of_isClosed_isBounded (hc1.inter (hc2.inter hc3))
    ((Metric.isBounded_closedBall (x := 0)).subset fun v hv ↦ by simpa using hv.2.2)

/-- **General existence of a maximiser.** A continuous function on `A → ℝ` that does not change
when a constant is added, and that is at most `K - δ ‖v‖` on weights with minimum `0`, attains
its maximum. -/
theorem exists_isMaxOn_of_coercive [Nonempty A] {F : (A → ℝ) → ℝ} (hF : Continuous F)
    (hconst : ∀ v t, F (fun a ↦ v a + t) = F v) {K δ : ℝ} (hδ : 0 < δ)
    (hK : ∀ v : A → ℝ, (∀ a, 0 ≤ v a) → (∃ a₀, v a₀ = 0) → F v ≤ K - δ * ‖v‖) :
    ∃ v, IsMaxOn F univ v := by
  have hF0 := hK 0 (fun _ ↦ le_rfl) ⟨Classical.arbitrary A, rfl⟩
  have h0 : (0 : A → ℝ) ∈ {v : A → ℝ | (∀ a, 0 ≤ v a) ∧ (∃ a₀, v a₀ = 0) ∧
      ‖v‖ ≤ (K - F 0) / δ} :=
    ⟨fun _ ↦ le_rfl, ⟨Classical.arbitrary A, rfl⟩, by
      rw [norm_zero]; exact div_nonneg (by simpa using hF0) hδ.le⟩
  obtain ⟨v, -, hmax⟩ := (isCompact_setOf_nonneg_exists_eq_zero_norm_le _).exists_isMaxOn
    ⟨0, h0⟩ hF.continuousOn
  refine ⟨v, isMaxOn_iff.2 fun w _ ↦ ?_⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_min w
  rw [← hconst w (-w a₀)]
  have hnn (a : A) : 0 ≤ w a + -w a₀ := by linarith [ha₀ a]
  have hz : w a₀ + -w a₀ = 0 := add_neg_cancel _
  by_cases hR : ‖fun a ↦ w a + -w a₀‖ ≤ (K - F 0) / δ
  · exact isMaxOn_iff.1 hmax _ ⟨hnn, ⟨a₀, hz⟩, hR⟩
  have h3 := mul_lt_mul_of_pos_left (lt_of_not_ge hR) hδ
  rw [mul_div_cancel₀ _ hδ.ne'] at h3
  linarith [hK _ hnn ⟨a₀, hz⟩, isMaxOn_iff.1 hmax 0 h0]

section Compact

variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ} {m : A → ℝ}

omit [Fintype A] in
/-- The envelope of continuous costs on a compact space is integrable. -/
theorem integrable_envelope [Finite A] (hc : ∀ a, Continuous (c a)) (v : A → ℝ) :
    Integrable (envelope c v) μ :=
  (continuous_envelope hc).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact

/-- The dual functional is Lipschitz in the weights, for the sup norm. -/
theorem abs_dual_sub_dual_le (hc : ∀ a, Continuous (c a)) (v w : A → ℝ) :
    |dual μ c m v - dual μ c m w| ≤ (μ.real univ + ∑ a, |m a|) * ‖v - w‖ := by
  cases isEmpty_or_nonempty A
  · rw [Subsingleton.elim v w]; simp
  have hint : |∫ x, envelope c v x ∂μ - ∫ x, envelope c w x ∂μ| ≤ μ.real univ * ‖v - w‖ := by
    rw [← integral_sub (integrable_envelope hc v) (integrable_envelope hc w), mul_comm,
      ← Real.norm_eq_abs]
    exact norm_integral_le_of_norm_le_const (Eventually.of_forall fun x ↦ by
      rw [Real.norm_eq_abs]; exact abs_envelope_sub_envelope_le x)
  have hsum : |∑ a, m a * v a - ∑ a, m a * w a| ≤ (∑ a, |m a|) * ‖v - w‖ := by
    rw [← Finset.sum_sub_distrib, Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a _ ↦ ?_)
    rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left
      (by simpa [Real.norm_eq_abs] using norm_le_pi_norm (v - w) a) (abs_nonneg _)
  rw [abs_le] at hint hsum ⊢
  simp only [dual]
  constructor <;> linarith [hint.1, hint.2, hsum.1, hsum.2]

/-- The dual functional is concave. -/
theorem concaveOn_dual (hc : ∀ a, Continuous (c a)) : ConcaveOn ℝ univ (dual μ c m) := by
  refine ⟨convex_univ, fun v _ w _ s t hs ht hst ↦ ?_⟩
  have hv := (integrable_envelope (μ := μ) hc v).const_mul s
  have hw := (integrable_envelope (μ := μ) hc w).const_mul t
  have hint : s * ∫ x, envelope c v x ∂μ + t * ∫ x, envelope c w x ∂μ ≤
      ∫ x, envelope c (s • v + t • w) x ∂μ := by
    rw [← integral_const_mul, ← integral_const_mul, ← integral_add hv hw]
    exact integral_mono (hv.add hw) (integrable_envelope hc _) fun x ↦ by
      simpa using (concaveOn_envelope (c := c) x).2 (mem_univ v) (mem_univ w) hs ht hst
  have hlin : ∑ a, m a * (s • v + t • w) a = s * ∑ a, m a * v a + t * ∑ a, m a * w a := by
    simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [dual, smul_eq_mul, hlin]
  linarith

/-- The dual functional is continuous. -/
theorem continuous_dual (hc : ∀ a, Continuous (c a)) : Continuous (dual μ c m) := by
  let K : NNReal :=
    ⟨μ.real univ + ∑ a, |m a|,
      add_nonneg measureReal_nonneg (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)⟩
  refine (LipschitzWith.of_dist_le_mul (K := K) fun v w ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm]
  exact abs_dual_sub_dual_le hc v w

/-- If the target masses add up to the total mass, the dual functional does not change when a
constant is added to all weights. -/
theorem dual_add_const [Nonempty A] (hc : ∀ a, Continuous (c a))
    (hm : ∑ a, m a = μ.real univ) (v : A → ℝ) (t : ℝ) :
    dual μ c m (fun a ↦ v a + t) = dual μ c m v := by
  simp only [dual, envelope_add_const, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hm]
  rw [integral_add (integrable_envelope hc v) (integrable_const t), integral_const, smul_eq_mul]
  ring

/-- Lowering the weight of `a` by `ε ≥ 0` changes the dual functional by
`ε m_a - ∫ max (ε - h_a) 0`, where `h_a` is the margin of `a`. -/
theorem dual_sub_single_sub_dual [DecidableEq A] (hc : ∀ a, Continuous (c a)) {ε : ℝ}
    (hε : 0 ≤ ε) (v : A → ℝ) (a : A) :
    dual μ c m (v - ε • Pi.single a (1 : ℝ)) - dual μ c m v =
      ε * m a - ∫ x, max (ε - margin c v a x) 0 ∂μ := by
  have : Nonempty A := ⟨a⟩
  have hmax : Integrable (fun x ↦ max (ε - margin c v a x) 0) μ :=
    ((continuous_const.sub (continuous_margin hc a)).max
      continuous_const).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  have hsum : ∑ b, m b * (v - ε • Pi.single a (1 : ℝ) : A → ℝ) b =
      ∑ b, m b * v b - ε * m a := by
    simp [mul_sub, Finset.sum_sub_distrib, Pi.single_apply, mul_comm]
  simp only [dual, envelope_sub_single hε, hsum]
  rw [integral_sub (integrable_envelope hc v) hmax]
  ring

omit [Fintype A] [CompactSpace X] in
/-- As `ε → 0⁺`, `ε⁻¹ ∫ max (ε - h_a) 0` tends to the volume of the cell of `a`. -/
theorem tendsto_integral_max_sub_div [Finite A] (hc : ∀ a, Continuous (c a)) (v : A → ℝ) (a : A) :
    Tendsto (fun ε ↦ (∫ x, max (ε - margin c v a x) 0 ∂μ) / ε) (𝓝[>] 0)
      (𝓝 (cellVolumes μ c v a)) := by
  have : Nonempty A := ⟨a⟩
  have hm := continuous_margin (v := v) hc a
  change Tendsto _ _ (𝓝 (μ.real (cell c v a)))
  simp_rw [← integral_div]
  rw [← integral_indicator_one (measurableSet_cell hc a)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun ε ↦
      (((continuous_const.sub hm).max continuous_const).div_const ε).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_const 1) (Eventually.of_forall fun x ↦ ?_)
  · have h0 := margin_nonneg (c := c) (v := v) a x
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_one hε]
    exact max_le (by linarith) hε.le
  by_cases hx : x ∈ cell c v a
  · have h0 : margin c v a x = 0 := mem_cell_iff_margin_eq_zero.1 hx
    refine tendsto_const_nhds.congr' (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
    simp [h0, hx, max_eq_left hε.le, hε.ne']
  · have hpos : 0 < margin c v a x :=
      (margin_nonneg a x).lt_of_ne (Ne.symm (mt mem_cell_iff_margin_eq_zero.2 hx))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsGT hpos] with ε hε
    simp [hx, max_eq_right (by linarith [hε.2] : ε - margin c v a x ≤ 0)]

/-- **One-sided derivative** (equation (2.9) in the paper). Lowering the weight of the site
`a` by `ε ≥ 0` changes the dual functional at the right derivative `m a - μ(𝕃^v_a)`. -/
theorem hasDerivWithinAt_dual_sub_single [DecidableEq A] (hc : ∀ a, Continuous (c a))
    (v : A → ℝ) (a : A) :
    HasDerivWithinAt (fun ε : ℝ ↦ dual μ c m (v - ε • Pi.single a (1 : ℝ)))
      (m a - cellVolumes μ c v a) (Ici 0) 0 := by
  have hI : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext; simp [lt_iff_le_and_ne, eq_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hI]
  refine ((tendsto_integral_max_sub_div (μ := μ) hc v a).const_sub (m a)).congr'
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  rw [slope_def_field, zero_smul, sub_zero, sub_zero, dual_sub_single_sub_dual hc hε.le]
  field_simp

/-- At a maximiser of the dual functional, every closed cell has volume at least its target
mass. -/
theorem le_cellVolumes_of_isMaxOn (hc : ∀ a, Continuous (c a)) {v : A → ℝ}
    (h : IsMaxOn (dual μ c m) univ v) (a : A) : m a ≤ cellVolumes μ c v a := by
  classical
  refine ge_of_tendsto (tendsto_integral_max_sub_div hc v a)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  have hdiff := dual_sub_single_sub_dual (μ := μ) (m := m) hc hε.le v a
  have hle := isMaxOn_iff.1 h (v - ε • Pi.single a (1 : ℝ)) (mem_univ _)
  rw [le_div_iff₀ hε]
  linarith

/-- At a maximiser whose distinct cells meet in null sets, every cell has exactly its target
mass, provided the target masses add up to the total mass. -/
theorem cellVolumes_eq_of_isMaxOn (hc : ∀ a, Continuous (c a)) (hm : ∑ a, m a = μ.real univ)
    {v : A → ℝ} (h : IsMaxOn (dual μ c m) univ v) (hv : NullTies μ c v) (a : A) :
    cellVolumes μ c v a = m a := by
  have : Nonempty A := ⟨a⟩
  exact (eq_of_forall_le_of_sum_le (le_cellVolumes_of_isMaxOn hc h)
    ((sum_cellVolumes_of_nullTies hc hv).trans hm.symm).le a).symm

/-- **Coercivity.** For nonnegative target masses, on weights with minimum `0`, the dual
functional is at most `K - (min_a m_a) ‖v‖`. -/
theorem exists_dual_le (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 ≤ m a) :
    ∃ K : ℝ, ∀ v : A → ℝ, (∀ a, 0 ≤ v a) → (∃ a₀, v a₀ = 0) →
      dual μ c m v ≤ K - (⨅ a, m a) * ‖v‖ := by
  have hint (a : A) : Integrable (c a) μ :=
    (hc a).integrable_of_hasCompactSupport (isClosed_tsupport _).isCompact
  refine ⟨∑ a, ∫ x, |c a x| ∂μ, fun v hv ⟨a₀, ha₀⟩ ↦ ?_⟩
  have : Nonempty A := ⟨a₀⟩
  have h1 : ∫ x, envelope c v x ∂μ ≤ ∑ a, ∫ x, |c a x| ∂μ :=
    (integral_mono (integrable_envelope hc v) (hint a₀).abs fun x ↦
      (envelope_le a₀ x).trans (by rw [ha₀, add_zero]; exact le_abs_self _)).trans
      (Finset.single_le_sum (f := fun a ↦ ∫ x, |c a x| ∂μ)
        (fun a _ ↦ integral_nonneg fun x ↦ abs_nonneg _) (Finset.mem_univ a₀))
  have hnorm : ‖v‖ ≤ ∑ a, v a :=
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun a _ ↦ hv a)).2 fun a ↦ by
      rw [Real.norm_of_nonneg (hv a)]
      exact Finset.single_le_sum (fun b _ ↦ hv b) (Finset.mem_univ a)
  have h2 : (⨅ a, m a) * ‖v‖ ≤ ∑ a, m a * v a :=
    calc (⨅ a, m a) * ‖v‖ ≤ (⨅ a, m a) * ∑ a, v a := mul_le_mul_of_nonneg_left hnorm (le_ciInf hm)
      _ = ∑ a, (⨅ b, m b) * v a := Finset.mul_sum _ _ _
      _ ≤ ∑ a, m a * v a := Finset.sum_le_sum fun a _ ↦
        mul_le_mul_of_nonneg_right (ciInf_le (Set.finite_range m).bddBelow a) (hv a)
  simp only [dual]
  linarith

/-- The dual functional has a maximiser when the target masses are positive and add up to the
total mass. -/
theorem exists_isMaxOn_dual [Nonempty A] (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a)
    (hsum : ∑ a, m a = μ.real univ) : ∃ v, IsMaxOn (dual μ c m) univ v := by
  obtain ⟨K, hK⟩ := exists_dual_le (μ := μ) hc fun a ↦ (hm a).le
  obtain ⟨a₀, ha₀⟩ := Finite.ciInf_mem m
  exact exists_isMaxOn_of_coercive (continuous_dual hc) (dual_add_const hc hsum)
    (ha₀ ▸ hm a₀) hK

section Group

variable {G : Type*} [Group G] [MulAction G A] [MulAction G X]

omit [Fintype A] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] in
/-- Moving the sites and the point by the same group element preserves the envelope. -/
theorem envelope_smul
    (hcG : ∀ (g : G) (a : A) (x : X), c (g • a) (g • x) = c a x) (g : G) (v : A → ℝ) (x : X) :
    envelope c (fun a ↦ v (g⁻¹ • a)) (g • x) = envelope c v x := by
  unfold envelope
  rw [← (MulAction.toPerm g : Equiv.Perm A).iInf_comp]
  simp [hcG]

omit [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] in
/-- The dual functional is invariant under a measure-preserving action that preserves the costs
and the target masses. -/
theorem dual_smul [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    (hcG : ∀ (g : G) (a : A) (x : X), c (g • a) (g • x) = c a x)
    (hmG : ∀ (g : G) (a : A), m (g • a) = m a) (g : G) (v : A → ℝ) :
    dual μ c m (fun a ↦ v (g⁻¹ • a)) = dual μ c m v := by
  have h1 (x : X) : envelope c (fun a ↦ v (g⁻¹ • a)) x = envelope c v (g⁻¹ • x) := by
    rw [← envelope_smul hcG g v (g⁻¹ • x), smul_inv_smul]
  have h2 : ∑ a, m a * v (g⁻¹ • a) = ∑ a, m a * v a :=
    Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun a ↦ by simp [hmG]
  simp only [dual, h1, h2, integral_smul_eq_self (fun x ↦ envelope c v x)]

omit [Fintype A] in
/-- The group average of weights is invariant. -/
theorem average_smul_invariant [Fintype G] (v : A → ℝ) (g : G) (a : A) :
    (Fintype.card G : ℝ)⁻¹ * ∑ h : G, v (h⁻¹ • g • a) =
      (Fintype.card G : ℝ)⁻¹ * ∑ h : G, v (h⁻¹ • a) := by
  congr 1
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ fun h ↦ by simp [mul_smul]

/-- Averaging over the group does not lower the dual functional (concavity and invariance). -/
theorem dual_average_ge [Fintype G] [MeasurableConstSMul G X] [SMulInvariantMeasure G X μ]
    (hc : ∀ a, Continuous (c a)) (hcG : ∀ (g : G) (a : A) (x : X), c (g • a) (g • x) = c a x)
    (hmG : ∀ (g : G) (a : A), m (g • a) = m a) (v : A → ℝ) :
    dual μ c m v ≤ dual μ c m fun a ↦ (Fintype.card G : ℝ)⁻¹ * ∑ g : G, v (g⁻¹ • a) := by
  have hG : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  have := (concaveOn_dual (μ := μ) (m := m) hc).le_map_sum (t := Finset.univ)
    (w := fun _ : G ↦ (Fintype.card G : ℝ)⁻¹) (p := fun g a ↦ v (g⁻¹ • a))
    (fun _ _ ↦ by positivity) (by simp [hG.ne']) fun _ _ ↦ mem_univ _
  simp only [dual_smul hcG hmG, smul_eq_mul, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul] at this
  convert this using 1
  · field_simp
  · congr 1
    ext a
    simp [Finset.sum_apply, Finset.mul_sum]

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
  have := Fintype.ofFinite G
  obtain ⟨v, hv⟩ := exists_isMaxOn_dual hc hm hsum
  exact ⟨_, average_smul_invariant v, fun u _ ↦
    (isMaxOn_iff.1 hv u (mem_univ u)).trans (dual_average_ge hc hcG hmG v)⟩

end Group

end Compact

end Posture.Laguerre
