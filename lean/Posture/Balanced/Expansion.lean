import Posture.Balanced.Overlap
import Posture.Balanced.Ray

/-!
# Actual finite denominator expansions of balanced Gram entries

The reference denominator is the diagonal part of the actual inverse Gram matrix.
The finite geometric expansion, its integrability and its remainder are related
directly to the actual Gram entry. The zero section vector is included.
-/

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The diagonal part of the actual inverse-Gram denominator. -/
noncomputable def diagonalDenominator (G : Matrix R R ℂ) (s : R → ℂ) : ℝ :=
  ∑ r, (G⁻¹ r r).re * Complex.normSq (s r)

/-- The relative perturbation `-E/D`, with the actual full denominator `D + E`. -/
noncomputable def relativeDenominator (G : Matrix R R ℂ) (s : R → ℂ) : ℝ :=
  (diagonalDenominator G s - (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re) / diagonalDenominator G s

/-- The integrand obtained by retaining the geometric powers `0, ..., L`. -/
noncomputable def gramExpansionIntegrand (G : Matrix R R ℂ) (s : R → ℂ)
    (L : ℕ) (a b : R) : ℂ :=
  s a * star (s b) *
    (((∑ j ∈ range (L + 1), relativeDenominator G s ^ j) / diagonalDenominator G s : ℝ) : ℂ)

/-- A finite Gram approximation with its denominator defined from the actual matrix. -/
noncomputable def gramExpansion {Ω : Type*} [MeasurableSpace Ω] (η : Measure Ω)
    (G : Matrix R R ℂ) (s : Ω → R → ℂ) (L : ℕ) (a b : R) : ℂ :=
  Fintype.card R * ∫ ω, gramExpansionIntegrand G (s ω) L a b ∂η

/-- The diagonal denominator is positive whenever the section vector is nonzero. -/
theorem diagonalDenominator_pos {G : Matrix R R ℂ} (hG : G.PosDef) {s : R → ℂ}
    (hs : s ≠ 0) : 0 < diagonalDenominator G s := by
  obtain ⟨r, hr⟩ := Function.ne_iff.1 hs
  exact (mul_pos (Complex.pos_iff.1 (hG.inv.diag_pos (i := r))).1
    (Complex.normSq_pos.2 hr)).trans_le
      (single_le_sum (fun i _ ↦ mul_nonneg
        (Complex.pos_iff.1 (hG.inv.diag_pos (i := i))).1.le (Complex.normSq_nonneg _)) (mem_univ r))

/-- Exact integrand remainder for the actual diagonal-denominator expansion. -/
theorem gramIntegrand_sub_expansion {G : Matrix R R ℂ} (hG : G.PosDef)
    (s : R → ℂ) (L : ℕ) (a b : R) :
    gramIntegrand G s a b - gramExpansionIntegrand G s L a b =
      (relativeDenominator G s : ℂ) ^ (L + 1) * gramIntegrand G s a b := by
  by_cases hs : s = 0
  · simp [hs, gramIntegrand, gramExpansionIntegrand]
  · have hq : 0 < (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re := hG.inv.re_dotProduct_pos hs
    have hgeom := inv_add_sub_geom_sum (D := diagonalDenominator G s)
      (E := (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re - diagonalDenominator G s)
      (diagonalDenominator_pos hG hs).ne' (by simpa using hq.ne') L
    simp only [← add_sub_assoc, add_sub_cancel_left, neg_sub] at hgeom
    have hc := congrArg (fun x : ℝ ↦ (x : ℂ)) hgeom
    unfold gramIntegrand gramExpansionIntegrand relativeDenominator
    push_cast at hc ⊢
    linear_combination (s a * star (s b)) * hc

section Measure

variable {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω}
  {G : Matrix R R ℂ} {s : Ω → R → ℂ}

/-- Measurable sections make the full Gram integrand strongly measurable. -/
theorem aestronglyMeasurable_gramIntegrand
    (hs : ∀ r, AEMeasurable (fun ω ↦ s ω r) η) (a b : R) :
    AEStronglyMeasurable (fun ω ↦ gramIntegrand G (s ω) a b) η := by
  apply AEMeasurable.aestronglyMeasurable
  simp only [gramIntegrand, dotProduct, Matrix.mulVec, Pi.star_apply]
  fun_prop

/-- Measurability of the relative perturbation follows from the sections. -/
theorem aestronglyMeasurable_relativeDenominator
    (hs : ∀ r, AEMeasurable (fun ω ↦ s ω r) η) :
    AEStronglyMeasurable (fun ω ↦ relativeDenominator G (s ω)) η := by
  sorry

end Measure

end Posture.Balanced
