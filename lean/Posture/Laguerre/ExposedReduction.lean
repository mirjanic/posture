import Posture.Laguerre.SourceExpansion
import Posture.Laguerre.Comparison
import Posture.Laguerre.Barriers

/-!
# Removing an exposed controlling site

When one site's price is globally dominated by another, removing it does
not change the envelope. Merging its target into the recipient gives the
reduced dual on the price wall. This is a finite dual identity; transport
plans and Calabi-Yau geometry are not inputs to the identity.
-/

open MeasureTheory Set

namespace Posture.Laguerre

variable {X A : Type*} [Fintype A] {c : A → X → ℝ} {v : A → ℝ} {δ γ : A}

omit [Fintype A] in
/-- A common price shift preserves unique ownership. -/
theorem uniqueCell_add_const (t : ℝ) (a : A) :
    uniqueCell c (fun b ↦ v b + t) a = uniqueCell c v a := by
  ext x
  simp only [uniqueCell, mem_ofPred_eq, ← add_assoc, add_lt_add_iff_right]

omit [Fintype A] in
/-- Removing a globally dominated price leaves the envelope unchanged. -/
theorem envelope_remove_dominated [Finite A] (hγ : γ ≠ δ)
    (hdom : ∀ x, c γ x + v γ ≤ c δ x + v δ) (x : X) :
    envelope c v x =
      envelope (fun a : {a : A // a ≠ δ} ↦ c a) (fun a ↦ v a) x := by
  let : Nonempty {a : A // a ≠ δ} := ⟨⟨γ, hγ⟩⟩
  let : Nonempty A := ⟨γ⟩
  refine le_antisymm (le_ciInf fun a ↦ envelope_le (c := c) (v := v) a.val x) ?_
  refine le_ciInf fun a ↦ ?_
  by_cases h : a = δ
  · simpa only [h] using
      (envelope_le (c := fun b : {b : A // b ≠ δ} ↦ c b) (v := fun b ↦ v b)
        ⟨γ, hγ⟩ x).trans (hdom x)
  · exact envelope_le (c := fun b : {b : A // b ≠ δ} ↦ c b)
      (v := fun b ↦ v b) ⟨a, h⟩ x

section Targets

variable [DecidableEq A] {m : A → ℝ}

/-- Targets after removing `δ` and adding its mass to `γ`. -/
def mergedTargets (m : A → ℝ) (hγ : γ ≠ δ) (a : {a : A // a ≠ δ}) : ℝ :=
  m a + if a = ⟨γ, hγ⟩ then m δ else 0

/-- The merged weighted sum differs by exactly the removed control's
contribution and its replacement at the recipient's weight. -/
theorem sum_mergedTargets_mul (hγ : γ ≠ δ) :
    (∑ a : {a : A // a ≠ δ}, mergedTargets m hγ a * v a) =
      (∑ a : A, m a * v a) - m δ * v δ + m δ * v γ := by
  have hsum := Fintype.sum_eq_add_sum_subtype_ne (fun a ↦ m a * v a) δ
  simp only [mergedTargets, add_mul, ite_mul, zero_mul, Finset.sum_add_distrib,
    Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  linarith

variable [MeasurableSpace X] {μ : Measure X}

/-- On a dominated price configuration the original and merged duals differ
by one explicit intercept term. No transport-plan theorem is used. -/
theorem dual_eq_merged_of_dominated (hγ : γ ≠ δ)
    (hdom : ∀ x, c γ x + v γ ≤ c δ x + v δ) :
    dual μ c m v =
      dual μ (fun a : {a : A // a ≠ δ} ↦ c a) (mergedTargets m hγ) (fun a ↦ v a) -
        m δ * (v δ - v γ) := by
  have henv := funext (envelope_remove_dominated hγ hdom)
  simp only [dual, henv, sum_mergedTargets_mul hγ]
  ring

end Targets

section Lift

variable [DecidableEq A]

omit [Fintype A] in
/-- Extend reduced weights to the exposed price wall. -/
def exposedLift (r : {a : A // a ≠ δ} → ℝ) (hγ : γ ≠ δ) (t : ℝ) : A → ℝ :=
  fun a ↦ if h : a = δ then r ⟨γ, hγ⟩ + t else r ⟨a, h⟩

omit [Fintype A] in
@[simp] theorem exposedLift_restrict (r : {a : A // a ≠ δ} → ℝ)
    (hγ : γ ≠ δ) (t : ℝ) (a : {a : A // a ≠ δ}) :
    exposedLift r hγ t a = r a := by
  simp only [exposedLift, dite_eq_right a.property]

omit [Fintype A] in
@[simp] theorem exposedLift_sub (r : {a : A // a ≠ δ} → ℝ)
    (hγ : γ ≠ δ) (t : ℝ) :
    exposedLift r hγ t δ - exposedLift r hγ t γ = t := by
  simp [exposedLift, hγ]

variable [MeasurableSpace X] {μ : Measure X} {m : A → ℝ} {t : ℝ}

/-- An original maximizer on the exposed wall restricts to a maximizer of
the problem with the control removed and its target merged. -/
theorem isMaxOn_merged_of_isMaxOn_wall (hγ : γ ≠ δ)
    (hcost : ∀ x, c γ x - t ≤ c δ x)
    (hv : IsMaxOn (dual μ c m) univ v) (hwall : v δ - v γ = t) :
    IsMaxOn (dual μ (fun a : {a : A // a ≠ δ} ↦ c a) (mergedTargets m hγ))
      univ (fun a ↦ v a) := by
  have hdom : ∀ x, c γ x + v γ ≤ c δ x + v δ := fun x ↦ by linarith [hcost x]
  refine isMaxOn_iff.2 fun r _ ↦ ?_
  have hdomr : ∀ x, c γ x + exposedLift r hγ t γ ≤ c δ x + exposedLift r hγ t δ :=
    fun x ↦ by linarith [hcost x, exposedLift_sub r hγ t]
  have hred : dual μ c m (exposedLift r hγ t) =
      dual μ (fun a : {a : A // a ≠ δ} ↦ c a) (mergedTargets m hγ) r - m δ * t := by
    simpa only [exposedLift_restrict, exposedLift_sub] using
      dual_eq_merged_of_dominated (m := m) hγ hdomr
  have hcurrent := dual_eq_merged_of_dominated (μ := μ) (m := m) hγ hdom
  rw [hwall] at hcurrent
  have hmax := isMaxOn_iff.1 hv (exposedLift r hγ t) (mem_univ _)
  linarith

end Lift

section Compact

variable [DecidableEq A] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {m : A → ℝ} {t : ℝ}

/-- If the reduced recipient cannot own its exposed set at any reduced
maximizer, the original exposed endpoint is strictly excluded. Only the
control's target must be positive. -/
theorem weight_sub_lt_of_isMaxOn_of_exposedReduction
    (hc : ∀ a, Continuous (c a)) (hv : IsMaxOn (dual μ c m) univ v)
    (hmδ : 0 < m δ) (hγ : γ ≠ δ) (hcost : ∀ x, c γ x - t ≤ c δ x)
    (hexclude : ∀ r : {a : A // a ≠ δ} → ℝ,
      IsMaxOn (dual μ (fun a : {a : A // a ≠ δ} ↦ c a) (mergedTargets m hγ)) univ r →
      Disjoint {x | c δ x = c γ x - t}
        (cell (fun a : {a : A // a ≠ δ} ↦ c a) r ⟨γ, hγ⟩)) :
    v δ - v γ < t := by
  have hvol := le_cellVolumes_of_isMaxOn hc hv δ
  obtain ⟨x, hx⟩ := nonempty_cell_of_pos (hmδ.trans_le hvol)
  have hweak : v δ - v γ ≤ t := by linarith [hx γ, hcost x]
  refine lt_of_le_of_ne hweak ?_
  intro hwall
  have hred := isMaxOn_merged_of_isMaxOn_wall hγ hcost hv hwall
  have hflat : x ∈ {x | c δ x = c γ x - t} := by
    change c δ x = c γ x - t
    linarith [hx γ, hcost x]
  have hmem : x ∈ cell (fun a : {a : A // a ≠ δ} ↦ c a) (fun a ↦ v a) ⟨γ, hγ⟩ := by
    intro a
    linarith [hx a, hcost x]
  exact (disjoint_left.1 (hexclude _ hred)) hflat hmem

/-- Two explicit barriers for the merged problem exclude an original
exposed endpoint. The recipient itself is the fixed reduced anchor. -/
theorem weight_sub_lt_of_isMaxOn_of_reduced_volume_barriers
    (hc : ∀ a, Continuous (c a)) (hv : IsMaxOn (dual μ c m) univ v)
    (hmδ : 0 < m δ) (hγ : γ ≠ δ) (hcost : ∀ x, c γ x - t ≤ c δ x)
    (l u : {a : A // a ≠ δ} → ℝ) (hanchor : l ⟨γ, hγ⟩ = u ⟨γ, hγ⟩)
    (hl : ∀ a : {a : A // a ≠ δ}, a ≠ ⟨γ, hγ⟩ →
      mergedTargets m hγ a < μ.real (uniqueCell (fun b ↦ c b.val) l a))
    (hu : ∀ a : {a : A // a ≠ δ}, a ≠ ⟨γ, hγ⟩ →
      cellVolumes μ (fun b ↦ c b.val) u a < mergedTargets m hγ a)
    (η : {a : A // a ≠ δ})
    (hprice : ∀ x ∈ {x | c δ x = c γ x - t}, c η x + u η < c γ x + l ⟨γ, hγ⟩) :
    v δ - v γ < t := by
  apply weight_sub_lt_of_isMaxOn_of_exposedReduction hc hv hmδ hγ hcost
  intro r hr
  let w : {a : A // a ≠ δ} → ℝ := fun a ↦ r a + (l ⟨γ, hγ⟩ - r ⟨γ, hγ⟩)
  have hclosed : ∀ a : {a : A // a ≠ δ},
      mergedTargets m hγ a ≤ cellVolumes μ (fun b : {a : A // a ≠ δ} ↦ c b) w a :=
    fun a ↦ by simpa only [cellVolumes, w, cell_add_const] using
      le_cellVolumes_of_isMaxOn (fun b : {a : A // a ≠ δ} ↦ hc b) hr a
  have hunique : ∀ a : {a : A // a ≠ δ},
      μ.real (uniqueCell (fun b : {a : A // a ≠ δ} ↦ c b) w a) ≤ mergedTargets m hγ a :=
    fun a ↦ by simpa only [w, uniqueCell_add_const] using
      uniqueCell_volume_le_of_isMaxOn (fun b : {a : A // a ≠ δ} ↦ hc b) hr a
  have hjl : l ⟨γ, hγ⟩ = w ⟨γ, hγ⟩ := by
    change l ⟨γ, hγ⟩ = r ⟨γ, hγ⟩ + (l ⟨γ, hγ⟩ - r ⟨γ, hγ⟩)
    ring
  have hdisj := disjoint_cell_of_volume_barriers (a := η) (b := ⟨γ, hγ⟩)
    hclosed hunique hjl
    (hjl.symm.trans hanchor) hl hu hprice
  simpa only [w, cell_add_const] using hdisj

end Compact

end Posture.Laguerre
