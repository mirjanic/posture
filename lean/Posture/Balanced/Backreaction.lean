import Posture.Balanced.Correlations
import Mathlib.Algebra.Ring.GeomSum

/-!
# Bounds for denominator expansions

The finite geometric identity writes the exact remainder of a diagonal-denominator
expansion as a power of the relative perturbation times the full Gram integrand. The
balanced equation then bounds the normalised remainder by the corresponding power of a
uniform perturbation bound. No site geometry or source regularity enters this estimate.

The operator-norm reduction for a normalised Hermitian matrix, and the identification of
the resulting remainder with a particular geometric expansion, remain separate inputs.
-/

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

/-- Exact finite remainder of a diagonal-denominator expansion. -/
theorem inv_add_sub_geom_sum {D E : ℝ} (hD : D ≠ 0) (hq : D + E ≠ 0) (L : ℕ) :
    (D + E)⁻¹ - (∑ j ∈ range (L + 1), (-E / D) ^ j) / D =
      (-E / D) ^ (L + 1) / (D + E) := by
  have hgeom := geom_sum_mul_neg (-E / D) (L + 1)
  field_simp [hD, hq] at hgeom ⊢
  linear_combination -hgeom

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The normalised Gram integrand is bounded by the mean of its two soft cells. -/
theorem norm_gramIntegrand_div_sqrt_le_mean {G : Matrix R R ℂ} (hG : G.PosDef)
    (s : R → ℂ) (r r' : R) :
    ‖gramIntegrand G s r r' / (Real.sqrt ((G r r).re * (G r' r').re) : ℂ)‖ ≤
      (softCell G s r + softCell G s r') / 2 := by
  rw [norm_gramIntegrand_div_sqrt hG, Real.sqrt_le_left (div_nonneg
    (add_nonneg (softCell_nonneg hG s r) (softCell_nonneg hG s r')) (by norm_num))]
  nlinarith [sq_nonneg (softCell G s r - softCell G s r')]

section Integral

variable {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω} {G : Matrix R R ℂ}
  {s : Ω → R → ℂ}

/-- Full balance implies integrability of every soft cell. -/
theorem integrable_softCell_of_balanced (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (r : R) : Integrable (fun ω ↦ softCell G (s ω) r) η := by
  let : Nonempty R := ⟨r⟩
  apply Integrable.of_integral_ne_zero
  rw [integral_softCell_eq_inv_card hG hbal]
  exact inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

/-- A uniformly bounded complex factor contributes at most that bound to a normalised
Gram entry. The bound uses the full balanced equation and applies to arbitrary measures. -/
theorem norm_card_integral_mul_normalized_gram_le (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    {b : Ω → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ ω, ‖b ω‖ ≤ ε) (r r' : R) :
    ‖(Fintype.card R : ℂ) * ∫ ω,
      b ω * (gramIntegrand G (s ω) r r' /
        (Real.sqrt ((G r r).re * (G r' r').re) : ℂ)) ∂η‖ ≤ ε := by
  rw [norm_mul, Complex.norm_natCast]
  let m : Ω → ℝ := fun ω ↦ (softCell G (s ω) r + softCell G (s ω) r') / 2
  have hi := integrable_softCell_of_balanced hG hbal
  have hm : Integrable m η := ((hi r).add (hi r')).div_const 2
  have hpt (ω) : ‖b ω * (gramIntegrand G (s ω) r r' /
      (Real.sqrt ((G r r).re * (G r' r').re) : ℂ))‖ ≤ ε * m ω := by
    simpa only [norm_mul] using mul_le_mul (hb ω)
      (norm_gramIntegrand_div_sqrt_le_mean hG (s ω) r r') (norm_nonneg _) hε
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le (hm.const_mul ε) (Eventually.of_forall hpt))
    (Nat.cast_nonneg (Fintype.card R))).trans_eq ?_
  simp only [m, integral_const_mul, integral_div, integral_add (hi r) (hi r'),
    integral_softCell_eq_inv_card hG hbal]
  let : Nonempty R := ⟨r⟩
  field_simp
  ring

/-- The analytic remainder bound for an order-`L` denominator expansion, once its relative
perturbation is bounded by `ε`. The finite geometric identity supplies the power `L + 1`. -/
theorem norm_card_integral_pow_mul_normalized_gram_le (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    {b : Ω → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ ω, ‖b ω‖ ≤ ε)
    (L : ℕ) (r r' : R) :
    ‖(Fintype.card R : ℂ) * ∫ ω,
      b ω ^ (L + 1) * (gramIntegrand G (s ω) r r' /
        (Real.sqrt ((G r r).re * (G r' r').re) : ℂ)) ∂η‖ ≤ ε ^ (L + 1) := by
  apply norm_card_integral_mul_normalized_gram_le hG hbal (pow_nonneg hε _)
  intro ω
  simpa only [norm_pow] using pow_le_pow_left₀ (norm_nonneg (b ω)) (hb ω) (L + 1)

end Integral

end Posture.Balanced
