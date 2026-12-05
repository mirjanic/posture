import Posture.Balanced.Backreaction
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Retaining absolute overlap in denominator remainders

The exact geometric remainder is a bounded factor times the full Gram integrand.
Keeping its absolute overlap gives an entry-dependent bound, stronger than replacing
the overlap by one. This needs neither a site/source identification nor a polytope.
-/

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

variable {R : Type*} [Fintype R] [DecidableEq R]
  {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω} {G : Matrix R R ℂ}
  {s : Ω → R → ℂ}

/-- A pointwise multiplicative decomposition bounds a normalised Gram integrand.
The weights need only sum to one for this pointwise statement. -/
theorem norm_normalized_gram_le_prod (hG : G.PosDef) (s : R → ℂ)
    {w : R → ℝ} (hw1 : ∑ r, w r = 1) (a b : R)
    (hdom : ‖s a‖ * ‖s b‖ ≤ ∏ r, Complex.normSq (s r) ^ w r) :
    ‖gramIntegrand G s a b / (Real.sqrt ((G a a).re * (G b b).re) : ℂ)‖ ≤
      ((∏ r, (G r r).re ^ w r) / Real.sqrt ((G a a).re * (G b b).re)) *
        ∏ r, softCell G s r ^ w r := by
  have hg : ∀ r, 0 < (G r r).re := fun r ↦ (Complex.pos_iff.1 (hG.diag_pos (i := r))).1
  have hq : 0 ≤ (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re := hG.inv.posSemidef.re_dotProduct_nonneg s
  set q := (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re with hqdef
  have hnorm : ‖gramIntegrand G s a b /
      (Real.sqrt ((G a a).re * (G b b).re) : ℂ)‖ =
      (‖s a‖ * ‖s b‖) / (q * Real.sqrt ((G a a).re * (G b b).re)) := by
    simp only [gramIntegrand, norm_div, norm_mul, norm_star, Complex.norm_real,
      ← hqdef, Real.norm_of_nonneg hq, Real.norm_of_nonneg (Real.sqrt_nonneg _), div_div]
  rcases hq.eq_or_lt with hq0 | hqpos
  · rw [hnorm, ← hq0, zero_mul, div_zero]
    exact mul_nonneg (div_nonneg (prod_nonneg fun r _ ↦ Real.rpow_nonneg (hg r).le _)
      (Real.sqrt_nonneg _)) (prod_nonneg fun r _ ↦ Real.rpow_nonneg (softCell_nonneg hG s r) _)
  · have hS : ∏ r, softCell G s r ^ w r =
        (∏ r, Complex.normSq (s r) ^ w r) / ((∏ r, (G r r).re ^ w r) * q) := by
      simp_rw [softCell, ← hqdef,
        Real.div_rpow (Complex.normSq_nonneg _) (mul_nonneg (hg _).le hq),
        Real.mul_rpow (hg _).le hq, prod_div_distrib, prod_mul_distrib]
      rw [← Real.rpow_sum_of_pos hqpos, hw1, Real.rpow_one]
    have hP : (∏ r, (G r r).re ^ w r) ≠ 0 :=
      (prod_pos fun r _ ↦ Real.rpow_pos_of_pos (hg r) _).ne'
    have hcancel : ((∏ r, (G r r).re ^ w r) /
        Real.sqrt ((G a a).re * (G b b).re)) *
        ((∏ r, Complex.normSq (s r) ^ w r) / ((∏ r, (G r r).re ^ w r) * q)) =
        (∏ r, Complex.normSq (s r) ^ w r) / (q * Real.sqrt ((G a a).re * (G b b).re)) := by
      field_simp [hP, hqpos.ne', (Real.sqrt_pos.2 (mul_pos (hg a) (hg b))).ne']
    rw [hnorm, hS, hcancel]
    exact div_le_div_of_nonneg_right hdom (mul_nonneg hq (Real.sqrt_nonneg _))

/-- Absolute overlaps are integrable under full balance, without source regularity. -/
theorem integrable_sqrt_mul_softCell (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (r r' : R) :
    Integrable (fun ω ↦ Real.sqrt (softCell G (s ω) r * softCell G (s ω) r')) η := by
  have hi := integrable_softCell_of_balanced hG hbal
  refine (((hi r).add (hi r')).div_const 2).mono'
    (Real.continuous_sqrt.comp_aestronglyMeasurable
      ((hi r).aestronglyMeasurable.mul (hi r').aestronglyMeasurable)) ?_
  exact Eventually.of_forall fun ω ↦ by
    simpa only [norm_gramIntegrand_div_sqrt hG,
      Real.norm_of_nonneg (Real.sqrt_nonneg _), Pi.add_apply] using
      norm_gramIntegrand_div_sqrt_le_mean hG (s ω) r r'

/-- A single dominating section controls a Gram integrand relative to its own
diagonal, without an exponential prefactor estimate for the target diagonals. -/
theorem norm_gramIntegrand_div_single_diag_le (hG : G.PosDef) (s : R → ℂ) (a b c : R)
    (hdom : ‖s a‖ * ‖s b‖ ≤ Complex.normSq (s c)) :
    ‖gramIntegrand G s a b / G c c‖ ≤ softCell G s c := by
  have hg : 0 < (G c c).re := (Complex.pos_iff.1 (hG.diag_pos (i := c))).1
  have hreal : ((G c c).re : ℂ) = G c c :=
    Complex.ext rfl (Complex.pos_iff.1 (hG.diag_pos (i := c))).2
  have hq : 0 ≤ (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re := hG.inv.posSemidef.re_dotProduct_nonneg s
  rw [← hreal]
  simp only [gramIntegrand, norm_div, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg hq, Real.norm_of_nonneg hg.le, div_div, softCell]
  simpa only [mul_comm (G c c).re] using
    div_le_div_of_nonneg_right hdom (mul_nonneg hg.le hq)

/-- A bounded factor in a Gram integral is controlled in units of a dominating
section's diagonal. This preserves midpoint units when estimating feedback. -/
theorem norm_card_integral_mul_gram_div_single_diag_le (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    {b : Ω → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ ω, ‖b ω‖ ≤ ε) (a a' c : R)
    (hdom : ∀ ω, ‖s ω a‖ * ‖s ω a'‖ ≤ Complex.normSq (s ω c)) :
    ‖(Fintype.card R : ℂ) * ∫ ω, b ω * (gramIntegrand G (s ω) a a' / G c c) ∂η‖ ≤ ε := by
  rw [norm_mul, Complex.norm_natCast]
  have hpt (ω : Ω) : ‖b ω * (gramIntegrand G (s ω) a a' / G c c)‖ ≤
      ε * softCell G (s ω) c := by
    simpa only [norm_mul] using mul_le_mul (hb ω)
      (norm_gramIntegrand_div_single_diag_le hG (s ω) a a' c (hdom ω)) (norm_nonneg _) hε
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le ((integrable_softCell_of_balanced hG hbal c).const_mul ε)
      (Eventually.of_forall hpt)) (Nat.cast_nonneg (Fintype.card R))).trans_eq ?_
  let : Nonempty R := ⟨c⟩
  simp [integral_const_mul, integral_softCell_eq_inv_card hG hbal, mul_left_comm]

/-- Hölder bounds the absolute overlap from any actual section decomposition.
There is no ray, monomial, lattice, or site/source identification hypothesis. -/
theorem card_integral_sqrt_mul_softCell_le_of_domination (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    {w : R → ℝ} (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) (a b : R)
    (hdom : ∀ ω, ‖s ω a‖ * ‖s ω b‖ ≤ ∏ r, Complex.normSq (s ω r) ^ w r) :
    Fintype.card R * ∫ ω, Real.sqrt (softCell G (s ω) a * softCell G (s ω) b) ∂η ≤
      (∏ r, (G r r).re ^ w r) / Real.sqrt ((G a a).re * (G b b).re) := by
  let : Nonempty R := ⟨a⟩
  have hg : ∀ r, 0 < (G r r).re := fun r ↦ (Complex.pos_iff.1 (hG.diag_pos (i := r))).1
  set K := (∏ r, (G r r).re ^ w r) / Real.sqrt ((G a a).re * (G b b).re)
  have hK0 : 0 ≤ K := div_nonneg
    (prod_nonneg fun r _ ↦ Real.rpow_nonneg (hg r).le _) (Real.sqrt_nonneg _)
  have hpt (ω : Ω) : ENNReal.ofReal (Real.sqrt (softCell G (s ω) a * softCell G (s ω) b)) ≤
      ENNReal.ofReal K * ∏ r, ENNReal.ofReal (softCell G (s ω) r) ^ w r := by
    have hh := norm_normalized_gram_le_prod hG (s ω) hw1 a b (hdom ω)
    rw [norm_gramIntegrand_div_sqrt hG] at hh
    refine (ENNReal.ofReal_le_ofReal hh).trans_eq ?_
    change ENNReal.ofReal (K * ∏ r, softCell G (s ω) r ^ w r) = _
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_prod_of_nonneg
      fun r _ ↦ Real.rpow_nonneg (softCell_nonneg hG (s ω) r) _]
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (softCell_nonneg hG (s ω) _) (hw0 _)]
  have hH := lintegral_prod_softCell_rpow_le
    (fun r ↦ (integrable_softCell_of_balanced hG hbal r).aemeasurable.ennreal_ofReal)
    (fun r ↦ lintegral_softCell_eq_inv_card hG hbal r) hw0 hw1
  apply (ENNReal.ofReal_le_ofReal_iff hK0).1
  rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
    ofReal_integral_eq_lintegral_ofReal (integrable_sqrt_mul_softCell hG hbal a b)
      (Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _)]
  refine (mul_le_mul_right (lintegral_mono hpt) (Fintype.card R : ℝ≥0∞)).trans ?_
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine (mul_le_mul_right (mul_le_mul_right hH (ENNReal.ofReal K))
    (Fintype.card R : ℝ≥0∞)).trans_eq ?_
  simp only [mul_left_comm (Fintype.card R : ℝ≥0∞) (ENNReal.ofReal K),
    ENNReal.mul_inv_cancel (by simp : (Fintype.card R : ℝ≥0∞) ≠ 0)
      (ENNReal.natCast_ne_top _), mul_one]

/-- A single dominating section gives the midpoint bound used for the first non-ray
target. The statement requires the section inequality itself, with no midpoint lattice. -/
theorem card_integral_sqrt_mul_softCell_le_of_single_site (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (a b c : R) (hdom : ∀ ω, ‖s ω a‖ * ‖s ω b‖ ≤ Complex.normSq (s ω c)) :
    Fintype.card R * ∫ ω, Real.sqrt (softCell G (s ω) a * softCell G (s ω) b) ∂η ≤
      (G c c).re / Real.sqrt ((G a a).re * (G b b).re) := by
  simpa [Pi.single_apply] using card_integral_sqrt_mul_softCell_le_of_domination hG hbal
    (w := Pi.single c 1) (fun r ↦ by
      simpa only [Pi.single_apply] using
        (ite_nonneg (p := r = c) (zero_le_one : (0 : ℝ) ≤ 1) le_rfl))
    (by simp [Pi.single_apply]) a b
    (by simpa [Pi.single_apply] using hdom)

/-- A bounded factor retains the absolute overlap of the chosen pair. -/
theorem norm_card_integral_mul_normalized_gram_le_overlap (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    {b : Ω → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ ω, ‖b ω‖ ≤ ε) (r r' : R) :
    ‖(Fintype.card R : ℂ) * ∫ ω,
      b ω * (gramIntegrand G (s ω) r r' /
        (Real.sqrt ((G r r).re * (G r' r').re) : ℂ)) ∂η‖ ≤
      ε * (Fintype.card R *
        ∫ ω, Real.sqrt (softCell G (s ω) r * softCell G (s ω) r') ∂η) := by
  rw [norm_mul, Complex.norm_natCast]
  refine (mul_le_mul_of_nonneg_left
    (norm_integral_le_of_norm_le ((integrable_sqrt_mul_softCell hG hbal r r').const_mul ε)
      (Eventually.of_forall fun ω ↦ ?_)) (Nat.cast_nonneg (Fintype.card R))).trans_eq ?_
  · simpa only [norm_mul, norm_gramIntegrand_div_sqrt hG] using
      mul_le_mul (hb ω) (le_refl (Real.sqrt (softCell G (s ω) r * softCell G (s ω) r')))
        (Real.sqrt_nonneg _) hε
  · simp only [integral_const_mul, mul_left_comm]

/-- The order-`L` remainder retains the absolute overlap factor. -/
theorem norm_card_integral_pow_mul_normalized_gram_le_overlap (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    {b : Ω → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ ω, ‖b ω‖ ≤ ε)
    (L : ℕ) (r r' : R) :
    ‖(Fintype.card R : ℂ) * ∫ ω,
      b ω ^ (L + 1) * (gramIntegrand G (s ω) r r' /
        (Real.sqrt ((G r r).re * (G r' r').re) : ℂ)) ∂η‖ ≤
      ε ^ (L + 1) * (Fintype.card R *
        ∫ ω, Real.sqrt (softCell G (s ω) r * softCell G (s ω) r') ∂η) := by
  apply norm_card_integral_mul_normalized_gram_le_overlap hG hbal (pow_nonneg hε _)
  exact fun ω ↦ by simpa only [norm_pow] using
    pow_le_pow_left₀ (norm_nonneg (b ω)) (hb ω) (L + 1)

/-- Hölder's diagonal product bound propagates directly to each finite-order remainder. -/
theorem norm_card_integral_pow_normalized_gram_le_of_domination (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    {w : R → ℝ} (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1)
    {b : Ω → ℂ} {ε : ℝ} (hε : 0 ≤ ε) (hb : ∀ ω, ‖b ω‖ ≤ ε)
    (L : ℕ) (a a' : R)
    (hdom : ∀ ω, ‖s ω a‖ * ‖s ω a'‖ ≤ ∏ r, Complex.normSq (s ω r) ^ w r) :
    ‖(Fintype.card R : ℂ) * ∫ ω,
      b ω ^ (L + 1) * (gramIntegrand G (s ω) a a' /
        (Real.sqrt ((G a a).re * (G a' a').re) : ℂ)) ∂η‖ ≤
      ε ^ (L + 1) * ((∏ r, (G r r).re ^ w r) /
        Real.sqrt ((G a a).re * (G a' a').re)) := by
  exact (norm_card_integral_pow_mul_normalized_gram_le_overlap hG hbal hε hb L a a').trans
    (mul_le_mul_of_nonneg_left
      (card_integral_sqrt_mul_softCell_le_of_domination hG hbal hw0 hw1 a a' hdom)
      (pow_nonneg hε _))

section Rates

omit [Fintype R] [DecidableEq R]

/-- Finite-order bound at the exact absolute-overlap rate, with polynomial prefactors. -/
theorem scaled_remainder_le_of_polynomial_overlap {t ε A Cε CA p a s J : ℝ}
    (ht : 0 < t) (hε : 0 ≤ ε) (hCε : 0 ≤ Cε)
    (hεbound : ε ≤ Cε * t ^ (-s)) (hA : 0 ≤ A)
    (hAbound : A ≤ CA * t ^ (-a) * Real.exp (-(J * t)))
    {z : ℂ} (m : ℕ) (hz : ‖z‖ ≤ ε ^ m * A) :
    t ^ p * Real.exp (J * t) * ‖z‖ ≤
      CA * Cε ^ m * t ^ (p - a - s * m) := by
  have hb : ‖z‖ ≤ (Cε * t ^ (-s)) ^ m * (CA * t ^ (-a) * Real.exp (-(J * t))) :=
    hz.trans (mul_le_mul (pow_le_pow_left₀ hε hεbound m) hAbound hA
      (pow_nonneg (mul_nonneg hCε (Real.rpow_nonneg ht.le _)) _))
  refine (mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.rpow_nonneg ht.le _)
    (Real.exp_pos _).le)).trans_eq ?_
  rw [mul_pow, ← Real.rpow_natCast (t ^ (-s)) m, ← Real.rpow_mul ht.le]
  calc
    _ = CA * Cε ^ m * (t ^ p * t ^ (-a) * t ^ (-s * m)) *
        (Real.exp (J * t) * Real.exp (-(J * t))) := by ring
    _ = _ := by
      simp only [← Real.rpow_add ht, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
        mul_one, sub_eq_add_neg, neg_mul]

omit [Fintype R] [DecidableEq R]

/-- A sharp overlap bound and a polynomial perturbation rate make a fixed-order
remainder negligible whenever `p < a + s * m`. Logarithmic diagonal convergence alone
does not supply the sharp overlap hypothesis. -/
theorem tendsto_scaled_remainder_of_polynomial_overlap {t ε A : ℕ → ℝ} {z : ℕ → ℂ}
    {Cε CA p a s J : ℝ} (ht : Tendsto t atTop atTop)
    (hCε : 0 ≤ Cε) (m : ℕ) (hp : p < a + s * m)
    (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ Cε * t n ^ (-s))
    (hA : ∀ᶠ n in atTop, 0 ≤ A n ∧ A n ≤ CA * t n ^ (-a) * Real.exp (-(J * t n)))
    (hz : ∀ᶠ n in atTop, ‖z n‖ ≤ ε n ^ m * A n) :
    Tendsto (fun n ↦ t n ^ p * Real.exp (J * t n) * ‖z n‖) atTop (𝓝 0) := by
  have hpos : 0 < -(p - a - s * m) := by linarith
  have hrate : Tendsto (fun n ↦ CA * Cε ^ m * t n ^ (p - a - s * m)) atTop (𝓝 0) := by
    simpa only [neg_neg, Function.comp_apply, mul_zero] using
      ((tendsto_rpow_neg_atTop hpos).comp ht).const_mul (CA * Cε ^ m)
  refine squeeze_zero' ((ht.eventually_gt_atTop 0).mono fun n hn ↦ mul_nonneg
    (mul_nonneg (Real.rpow_nonneg hn.le _) (Real.exp_pos _).le) (norm_nonneg _)) ?_ hrate
  exact (Filter.Eventually.and (ht.eventually_gt_atTop 0) (hε.and (hA.and hz))).mono
    fun n ⟨htn, hεn, hAn, hzn⟩ ↦ scaled_remainder_le_of_polynomial_overlap
      htn hεn.1 hCε hεn.2 hAn.1 hAn.2 m hzn

omit [Fintype R] [DecidableEq R]

/-- The same criterion preserves the complex amplitude, including its phase. -/
theorem tendsto_scaled_complex_remainder_of_polynomial_overlap {t ε A : ℕ → ℝ}
    {z : ℕ → ℂ} {Cε CA p a s J : ℝ} (ht : Tendsto t atTop atTop)
    (hCε : 0 ≤ Cε) (m : ℕ) (hp : p < a + s * m)
    (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ Cε * t n ^ (-s))
    (hA : ∀ᶠ n in atTop, 0 ≤ A n ∧ A n ≤ CA * t n ^ (-a) * Real.exp (-(J * t n)))
    (hz : ∀ᶠ n in atTop, ‖z n‖ ≤ ε n ^ m * A n) :
    Tendsto (fun n ↦ ((t n ^ p * Real.exp (J * t n) : ℝ) : ℂ) * z n) atTop (𝓝 0) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine (tendsto_scaled_remainder_of_polynomial_overlap ht hCε m hp hε hA hz).congr' ?_
  exact (ht.eventually_gt_atTop 0).mono fun n hn ↦ by
    simp only [sub_zero, norm_mul, Complex.norm_real, Real.norm_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hn.le _) (Real.exp_pos _).le)]

end Rates

section Sequence

variable {Ωs : ℕ → Type*} [∀ n, MeasurableSpace (Ωs n)] {ηs : ∀ n, Measure (Ωs n)}
  {Gs : ℕ → Matrix R R ℂ} {ss : ∀ n, Ωs n → R → ℂ}

/-- A fixed-order Gram remainder is negligible at the proposed amplitude scale when its
absolute overlap has a sharp bound at that exponential rate. The matrices and source
spaces may vary, and no identification between sites and source is used. -/
theorem tendsto_scaled_normalized_gram_remainder (hG : ∀ n, (Gs n).PosDef)
    (hbal : ∀ n r r', Gs n r r' =
      Fintype.card R * ∫ ω, gramIntegrand (Gs n) (ss n ω) r r' ∂ηs n)
    {t ε : ℕ → ℝ} {b : ∀ n, Ωs n → ℂ} {Cε CA p a s J : ℝ}
    (ht : Tendsto t atTop atTop) (hCε : 0 ≤ Cε) (L : ℕ) (hp : p < a + s * (L + 1))
    (hε : ∀ᶠ n in atTop, 0 ≤ ε n ∧ ε n ≤ Cε * t n ^ (-s))
    (hb : ∀ᶠ n in atTop, ∀ ω, ‖b n ω‖ ≤ ε n) (r r' : R)
    (hA : ∀ᶠ n in atTop,
      Fintype.card R * ∫ ω, Real.sqrt (softCell (Gs n) (ss n ω) r *
        softCell (Gs n) (ss n ω) r') ∂ηs n ≤ CA * t n ^ (-a) * Real.exp (-(J * t n))) :
    Tendsto (fun n ↦ ((t n ^ p * Real.exp (J * t n) : ℝ) : ℂ) *
      ((Fintype.card R : ℂ) * ∫ ω, b n ω ^ (L + 1) *
        (gramIntegrand (Gs n) (ss n ω) r r' /
          (Real.sqrt ((Gs n r r).re * (Gs n r' r').re) : ℂ)) ∂ηs n)) atTop (𝓝 0) := by
  refine tendsto_scaled_complex_remainder_of_polynomial_overlap (CA := CA)
    (A := fun n ↦ Fintype.card R * ∫ ω,
      Real.sqrt (softCell (Gs n) (ss n ω) r * softCell (Gs n) (ss n ω) r') ∂ηs n)
    ht hCε (L + 1) (by exact_mod_cast hp) hε ?_ ?_
  · exact hA.mono fun n hn ↦ ⟨mul_nonneg (Nat.cast_nonneg _)
      (integral_nonneg fun _ ↦ Real.sqrt_nonneg _), hn⟩
  · exact (hε.and hb).mono fun n ⟨hεn, hbn⟩ ↦
      norm_card_integral_pow_mul_normalized_gram_le_overlap (hG n) (hbal n)
        hεn.1 hbn L r r'

end Sequence

end Posture.Balanced
