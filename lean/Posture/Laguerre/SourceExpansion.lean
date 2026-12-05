import Posture.Laguerre.Dual

/-!
# Expanding source transfers at a dual maximizer

The unique-owner region has mass at most its target at every maximizer. Together with
the existing lower bound on closed-cell mass, this excludes a source transfer that expands
a closed cell into another site's unique-owner region by too large a factor. No symmetry
of the source, sites or weights is assumed.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Posture.Laguerre

variable {X A : Type*}

/-- The points where `a` is the unique minimizing site. -/
def uniqueCell (c : A → X → ℝ) (v : A → ℝ) (a : A) : Set X :=
  {x | ∀ b, b ≠ a → c a x + v a < c b x + v b}

/-- A source map sends a full-measure part of one closed cell into another site's unique
region and expands its measure by at least `γ`. Null exceptional subsets may be discarded
before applying the map. This is a geometric certificate, not a null-tie assumption. -/
def HasSourceExpansion [MeasurableSpace X] (μ : Measure X) (c : A → X → ℝ)
    (v : A → ℝ) (a b : A) (γ : ℝ) : Prop :=
  ∃ (E : Set X) (T : X → X), E =ᵐ[μ] cell c v a ∧
    T '' E ⊆ uniqueCell c v b ∧ γ * μ.real E ≤ μ.real (T '' E)

theorem uniqueCell_subset_cell {c : A → X → ℝ} {v : A → ℝ} (a : A) :
    uniqueCell c v a ⊆ cell c v a := by
  intro x hx b
  by_cases hba : b = a
  · subst b; exact le_rfl
  · exact (hx b hba).le

section Finite

variable [Finite A] [DecidableEq A] {c : A → X → ℝ} {v : A → ℝ}

/-- Raising one weight increases the lower envelope by a quantity between zero and the raise. -/
theorem envelope_add_single_bounds {ε : ℝ} (hε : 0 ≤ ε) (a : A) (x : X) :
    0 ≤ envelope c (v + ε • Pi.single a 1) x - envelope c v x ∧
      envelope c (v + ε • Pi.single a 1) x - envelope c v x ≤ ε := by
  have : Nonempty A := ⟨a⟩
  constructor
  · exact sub_nonneg.2 (envelope_mono (fun b ↦ by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
      split_ifs <;> linarith) x)
  · have h := envelope_le_envelope_add (c := c) (v := v + ε • Pi.single a 1)
      (w := v) (t := ε) (fun b ↦ by
        simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        split_ifs <;> linarith) x
    linarith

/-- At a point not uniquely owned by `a`, raising its weight leaves the envelope unchanged. -/
theorem envelope_add_single_eq_of_not_mem_uniqueCell {ε : ℝ} (hε : 0 ≤ ε) (a : A)
    {x : X} (hx : x ∉ uniqueCell c v a) :
    envelope c (v + ε • Pi.single a 1) x = envelope c v x := by
  have : Nonempty A := ⟨a⟩
  obtain ⟨b, hb⟩ := exists_eq_envelope (c := c) (v := v) x
  have hex : ∃ b, b ≠ a ∧ c b x + v b = envelope c v x := by
    by_cases hba : b = a
    · subst b
      simp only [uniqueCell, mem_ofPred_eq, not_forall, not_lt] at hx
      obtain ⟨b, hba, hle⟩ := hx
      exact ⟨b, hba, le_antisymm (by linarith) (envelope_le b x)⟩
    · exact ⟨b, hba, hb⟩
  obtain ⟨b, hba, hb⟩ := hex
  refine le_antisymm ?_
    (sub_nonneg.1 (envelope_add_single_bounds (c := c) (v := v) hε a x).1)
  have h := envelope_le (c := c) (v := v + ε • Pi.single a 1) b x
  simpa [Pi.single_apply, hba, hb] using h

/-- At a uniquely owned point, a sufficiently small weight increase is passed to the envelope. -/
theorem eventually_envelope_add_single_eq_of_mem_uniqueCell (a : A)
    {x : X} (hx : x ∈ uniqueCell c v a) :
    ∀ᶠ ε : ℝ in 𝓝[>] 0,
      envelope c (v + ε • Pi.single a 1) x = envelope c v x + ε := by
  have : Nonempty A := ⟨a⟩
  have hev : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ b,
      c a x + (v + ε • Pi.single a 1 : A → ℝ) a ≤
        c b x + (v + ε • Pi.single a 1 : A → ℝ) b := by
    refine eventually_all.2 fun b ↦ ?_
    by_cases hba : b = a
    · subst b; exact Eventually.of_forall fun _ ↦ le_rfl
    · have hgap : 0 < c b x + v b - (c a x + v a) := sub_pos.2 (hx b hba)
      filter_upwards [Ioo_mem_nhdsGT hgap] with ε hε
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
        hba, ↓reduceIte, mul_one, mul_zero, add_zero]
      linarith [hε.2]
  filter_upwards [hev] with ε hε
  rw [envelope_eq_of_mem_cell (show x ∈ cell c (v + ε • Pi.single a 1) a from hε),
    envelope_eq_of_mem_cell (uniqueCell_subset_cell a hx)]
  simp [add_assoc]

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

omit [DecidableEq A] [MeasurableSpace X] [OpensMeasurableSpace X] in
theorem isOpen_uniqueCell (hc : ∀ a, Continuous (c a)) (a : A) :
    IsOpen (uniqueCell c v a) := by
  have heq : uniqueCell c v a = ⋂ b : {b : A // b ≠ a},
      {x | c a x + v a < c b x + v b} := by
    ext x
    simp [uniqueCell]
  rw [heq]
  exact isOpen_iInter_of_finite fun b ↦ isOpen_lt ((hc a).add continuous_const)
    ((hc b).add continuous_const)

omit [DecidableEq A] in
theorem measurableSet_uniqueCell (hc : ∀ a, Continuous (c a)) (a : A) :
    MeasurableSet (uniqueCell c v a) :=
  (isOpen_uniqueCell hc a).measurableSet

variable {μ : Measure X} [IsFiniteMeasure μ]

/-- The right difference quotient for raising one weight converges to unique-owner mass. -/
theorem tendsto_integral_envelope_add_single_div (hc : ∀ a, Continuous (c a))
    (v : A → ℝ) (a : A) :
    Tendsto (fun ε : ℝ ↦
      (∫ x, envelope c (v + ε • Pi.single a 1) x - envelope c v x ∂μ) / ε)
      (𝓝[>] 0) (𝓝 (μ.real (uniqueCell c v a))) := by
  simp_rw [← integral_div]
  rw [← integral_indicator_one (measurableSet_uniqueCell hc a)]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ ↦ 1)
    (Eventually.of_forall fun ε ↦
      (((continuous_envelope hc).sub (continuous_envelope hc)).div_const ε).aestronglyMeasurable)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ Eventually.of_forall fun x ↦ ?_)
    (integrable_const 1) (Eventually.of_forall fun x ↦ ?_)
  · have hb := envelope_add_single_bounds (c := c) (v := v) hε.le a x
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg hb.1 hε.le), div_le_one hε]
    exact hb.2
  · by_cases hx : x ∈ uniqueCell c v a
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_envelope_add_single_eq_of_mem_uniqueCell a hx,
        self_mem_nhdsWithin] with ε heq (hε : 0 < ε)
      simp [heq, hx, hε.ne']
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      simp [envelope_add_single_eq_of_not_mem_uniqueCell hε.le a hx, hx]

end Finite

section Compact

variable [Fintype A] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ}
  {m v : A → ℝ}

/-- Raising one weight changes the dual by the envelope increase minus the raised target term. -/
theorem dual_add_single_sub_dual [DecidableEq A] (hc : ∀ a, Continuous (c a))
    (v : A → ℝ) (a : A) (ε : ℝ) :
    dual μ c m (v + ε • Pi.single a 1) - dual μ c m v =
      (∫ x, envelope c (v + ε • Pi.single a 1) x - envelope c v x ∂μ) - ε * m a := by
  have hsum : ∑ b, m b * (v + ε • Pi.single a 1 : A → ℝ) b =
      ∑ b, m b * v b + ε * m a := by
    simp [mul_add, Finset.sum_add_distrib, Pi.single_apply, mul_comm]
  rw [integral_sub (integrable_envelope hc _) (integrable_envelope hc _)]
  simp only [dual, hsum]
  ring

/-- The right derivative for raising one weight is unique-owner mass minus target mass. -/
theorem hasDerivWithinAt_dual_add_single [DecidableEq A] (hc : ∀ a, Continuous (c a))
    (v : A → ℝ) (a : A) :
    HasDerivWithinAt (fun ε : ℝ ↦ dual μ c m (v + ε • Pi.single a 1))
      (μ.real (uniqueCell c v a) - m a) (Ici 0) 0 := by
  have hI : Ici (0 : ℝ) \ {0} = Ioi 0 := by
    ext; simp [lt_iff_le_and_ne, eq_comm]
  rw [hasDerivWithinAt_iff_tendsto_slope, hI]
  refine ((tendsto_integral_envelope_add_single_div (μ := μ) hc v a).sub_const (m a)).congr'
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  rw [slope_def_field, zero_smul, add_zero, sub_zero, dual_add_single_sub_dual hc]
  field_simp

/-- At a dual maximizer, unique-owner mass is at most the target mass. Unlike a cell-volume
identity, this remains valid in the presence of positive-volume ties. -/
theorem uniqueCell_volume_le_of_isMaxOn (hc : ∀ a, Continuous (c a))
    (hv : IsMaxOn (dual μ c m) univ v) (a : A) :
    μ.real (uniqueCell c v a) ≤ m a := by
  classical
  refine le_of_tendsto (tendsto_integral_envelope_add_single_div hc v a)
    (eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) ↦ ?_)
  have hdiff := dual_add_single_sub_dual (μ := μ) (m := m) hc v a ε
  have hle := isMaxOn_iff.1 hv (v + ε • Pi.single a 1) (mem_univ _)
  rw [div_le_iff₀ hε]
  linarith

/-- **Expanding-source contradiction.** At a maximizer no full-measure closed cell can be
expanded into a unique-owner region whose target is strictly smaller than the expanded
source target. Both one-sided mass inequalities are used; null ties are not assumed. -/
theorem not_hasSourceExpansion_of_isMaxOn (hc : ∀ a, Continuous (c a))
    (hv : IsMaxOn (dual μ c m) univ v) {a b : A} {γ : ℝ} (hγ : 0 ≤ γ)
    (hm : m b < γ * m a) : ¬ HasSourceExpansion μ c v a b γ := by
  rintro ⟨E, T, hE, himage, hexpand⟩
  have hclosed : m a ≤ μ.real E := by
    rw [measureReal_congr hE]
    exact le_cellVolumes_of_isMaxOn hc hv a
  have hupper := uniqueCell_volume_le_of_isMaxOn hc hv b
  have himage_mass : μ.real (T '' E) ≤ μ.real (uniqueCell c v b) := measureReal_mono himage
  have hlower := mul_le_mul_of_nonneg_left hclosed hγ
  linarith

/-- A general null-tie criterion: every positive-volume collision must provide an expanding
source certificate. The sites need not form a lattice and no group action is present. -/
theorem nullTies_of_isMaxOn_of_sourceExpansion (hc : ∀ a, Continuous (c a))
    (hv : IsMaxOn (dual μ c m) univ v)
    (htransfer : ∀ a b, a ≠ b → μ (cell c v a ∩ cell c v b) ≠ 0 →
      ∃ i j γ, 0 ≤ γ ∧ m j < γ * m i ∧ HasSourceExpansion μ c v i j γ) :
    NullTies μ c v := by
  intro a b hab
  by_contra hpos
  obtain ⟨i, j, γ, hγ, hm, hT⟩ := htransfer a b hab hpos
  exact not_hasSourceExpansion_of_isMaxOn hc hv hγ hm hT

/-- Under the expanding-source collision criterion, an optimizer has the prescribed closed
cell masses exactly. This is the input needed by the abstract balanced-limit theorem. -/
theorem cellVolumes_eq_of_isMaxOn_of_sourceExpansion (hc : ∀ a, Continuous (c a))
    (hsum : ∑ a, m a = μ.real univ) (hv : IsMaxOn (dual μ c m) univ v)
    (htransfer : ∀ a b, a ≠ b → μ (cell c v a ∩ cell c v b) ≠ 0 →
      ∃ i j γ, 0 ≤ γ ∧ m j < γ * m i ∧ HasSourceExpansion μ c v i j γ)
    (a : A) : cellVolumes μ c v a = m a :=
  cellVolumes_eq_of_isMaxOn hc hsum hv
    (nullTies_of_isMaxOn_of_sourceExpansion hc hv htransfer) a

/-- The expanding-source criterion supplies a dual optimizer with null overlaps and exact
positive prescribed masses. This replaces the symmetry-based existence route when the
geometric transfers can be constructed. -/
theorem exists_cellVolumes_eq_of_sourceExpansion [Nonempty A] (hc : ∀ a, Continuous (c a))
    (hm : ∀ a, 0 < m a) (hsum : ∑ a, m a = μ.real univ)
    (htransfer : ∀ (v : A → ℝ) (a b : A), a ≠ b →
      μ (cell c v a ∩ cell c v b) ≠ 0 →
      ∃ i j γ, 0 ≤ γ ∧ m j < γ * m i ∧ HasSourceExpansion μ c v i j γ) :
    ∃ v : A → ℝ, IsMaxOn (dual μ c m) univ v ∧ NullTies μ c v ∧
      ∀ a, cellVolumes μ c v a = m a := by
  obtain ⟨v, hv⟩ := exists_isMaxOn_dual hc hm hsum
  have hnull := nullTies_of_isMaxOn_of_sourceExpansion hc hv (htransfer v)
  exact ⟨v, hv, hnull, cellVolumes_eq_of_isMaxOn hc hsum hv hnull⟩

end Compact

end Posture.Laguerre
