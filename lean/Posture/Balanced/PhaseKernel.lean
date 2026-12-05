import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# A decreasing transverse kernel for the quartic midpoint source

The compact integral is the transverse kernel after `v = tanh u`. Its strict
decrease makes the paired angular contribution negative. The identification with
the geometric reduced model, and the full-fibre approximation, are separate inputs.
-/

open MeasureTheory Filter Topology Set

namespace Posture.Balanced

/-- The compact transverse density after the hyperbolic substitution. -/
noncomputable def transverseDensity (l v : ℝ) : ℝ :=
  ((1 - v ^ 2) + 2 * l * (1 + v ^ 2))⁻¹

/-- Compact form of `integral_R 1 / (1 + 2 l cosh(2u)) du`. -/
noncomputable def transverseKernel (l : ℝ) : ℝ :=
  ∫ v in (-1 : ℝ)..1, transverseDensity l v

/-- The compact denominator is positive, including at both endpoints. -/
theorem transverseDenominator_pos {l v : ℝ} (hl : 0 < l) (hv : v ∈ Icc (-1 : ℝ) 1) :
    0 < (1 - v ^ 2) + 2 * l * (1 + v ^ 2) := by
  have hv2 : v ^ 2 ≤ 1 := (sq_le_one_iff_abs_le_one v).2 (abs_le.2 hv)
  nlinarith [mul_nonneg hl.le (sq_nonneg v)]

/-- The density is continuous on the closed integration interval. -/
theorem continuousOn_transverseDensity {l : ℝ} (hl : 0 < l) :
    ContinuousOn (transverseDensity l) (Icc (-1 : ℝ) 1) := by
  exact (by fun_prop : ContinuousOn (fun v : ℝ ↦
    (1 - v ^ 2) + 2 * l * (1 + v ^ 2)) (Icc (-1 : ℝ) 1)).inv₀
      (fun v hv ↦ (transverseDenominator_pos hl hv).ne')

/-- Strict pointwise decrease with respect to the positive transverse parameter. -/
theorem transverseDensity_strictAnti {l m v : ℝ} (hl : 0 < l) (hlm : l < m)
    (hv : v ∈ Icc (-1 : ℝ) 1) : transverseDensity m v < transverseDensity l v := by
  rw [transverseDensity, transverseDensity,
    inv_lt_inv₀ (transverseDenominator_pos (hl.trans hlm) hv) (transverseDenominator_pos hl hv)]
  nlinarith [mul_nonneg (sub_pos.2 hlm).le (sq_nonneg v)]

/-- The transverse integral is strictly decreasing on the positive parameters. -/
theorem strictAntiOn_transverseKernel : StrictAntiOn transverseKernel (Ioi (0 : ℝ)) := by
  intro l hl m hm hlm
  exact intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt
    (by norm_num) (continuousOn_transverseDensity hm) (continuousOn_transverseDensity hl)
    (fun v hv ↦ (transverseDensity_strictAnti hl hlm ⟨hv.1.le, hv.2⟩).le)
    ⟨0, by norm_num, transverseDensity_strictAnti hl hlm (by norm_num)⟩

/-- Every nontrivial antipodal pair has negative signed contribution. -/
theorem transverseKernel_pair_neg {h q c : ℝ} (hh : 0 < h) (hq : 0 < q)
    (hq1 : q < 1) (hc : 0 < c) (hc1 : c ≤ 1) :
    c * (transverseKernel (h * Real.sqrt ((1 - q) ^ 2 + 2 * q * (1 + c))) -
      transverseKernel (h * Real.sqrt ((1 - q) ^ 2 + 2 * q * (1 - c)))) < 0 := by
  have hm : 0 < (1 - q) ^ 2 + 2 * q * (1 - c) :=
    add_pos_of_pos_of_nonneg (pow_pos (sub_pos.2 hq1) 2)
      (mul_nonneg (mul_pos (by norm_num) hq).le (sub_nonneg.2 hc1))
  have hmp : (1 - q) ^ 2 + 2 * q * (1 - c) < (1 - q) ^ 2 + 2 * q * (1 + c) := by
    nlinarith [mul_pos hq hc]
  exact mul_neg_of_pos_of_neg hc (sub_neg.2
    (strictAntiOn_transverseKernel (mul_pos hh (Real.sqrt_pos.2 hm))
      (mul_pos hh (Real.sqrt_pos.2 (hm.trans hmp)))
      (mul_lt_mul_of_pos_left (Real.sqrt_lt_sqrt hm.le hmp) hh)))

/-- The positive compact density has a positive integral. -/
theorem transverseKernel_pos {l : ℝ} (hl : 0 < l) : 0 < transverseKernel l := by
  exact intervalIntegral.integral_pos (by norm_num) (continuousOn_transverseDensity hl)
    (fun v hv ↦ (inv_pos.2 (transverseDenominator_pos hl ⟨hv.1.le, hv.2⟩)).le)
    ⟨0, by norm_num, inv_pos.2 (transverseDenominator_pos hl (by norm_num))⟩

/-- The critical parameter checks the factor in the transverse normalisation. -/
theorem transverseKernel_one_half : transverseKernel (1 / 2) = 1 := by
  have hd (v : ℝ) : (1 - v ^ 2) + 2 * (1 / 2 : ℝ) * (1 + v ^ 2) = 2 := by ring
  norm_num [transverseKernel, transverseDensity, hd]

section Radial

/-- Integrability of the uniform radial majorant for a positive binomial degree. -/
theorem integrable_exp_neg_mul_abs {d : ℝ} (hd : 0 < d) :
    Integrable (fun s : ℝ ↦ Real.exp (-d * |s|)) := by
  have hl : IntegrableOn (fun s : ℝ ↦ Real.exp (-d * |s|)) (Iic 0) :=
    (integrableOn_exp_mul_Iic hd 0).congr_fun
      (fun s hs ↦ by simp [abs_of_nonpos (mem_Iic.1 hs)]) measurableSet_Iic
  have hr : IntegrableOn (fun s : ℝ ↦ Real.exp (-d * |s|)) (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.2 hd) 0).congr_fun
      (fun s hs ↦ by simp [abs_of_pos (mem_Ioi.1 hs)]) measurableSet_Ioi
  simpa only [Iic_union_Ioi, integrableOn_univ] using integrableOn_union.2 ⟨hl, hr⟩

/-- The radial integral fixes the source coefficient and its dependence on degree. -/
theorem integral_exp_neg_mul_abs {d : ℝ} (hd : 0 < d) :
    ∫ s : ℝ, Real.exp (-d * |s|) = 2 / d := by
  rw [← integral_add_compl (s := Iic (0 : ℝ)) measurableSet_Iic
    (integrable_exp_neg_mul_abs hd), compl_Iic]
  have hl : (∫ x : ℝ in Iic 0, Real.exp (-d * |x|)) = ∫ x : ℝ in Iic 0, Real.exp (d * x) :=
    setIntegral_congr_fun measurableSet_Iic fun x hx ↦ by simp [abs_of_nonpos (mem_Iic.1 hx)]
  have hr : (∫ x : ℝ in Ioi 0, Real.exp (-d * |x|)) = ∫ x : ℝ in Ioi 0, Real.exp (-d * x) :=
    setIntegral_congr_fun measurableSet_Ioi fun x hx ↦ by simp [abs_of_pos (mem_Ioi.1 hx)]
  rw [hl, hr, integral_exp_mul_Iic hd, integral_exp_mul_Ioi (neg_lt_zero.2 hd)]
  simp [div_eq_mul_inv, two_mul]

end Radial

/-- Once the angular profile has its paired majorant and binomial pointwise limit,
dominated convergence fixes the nonzero integrated source, independently of wall profiles.
The angular analysis supplying these hypotheses is not assumed to follow from polarity. -/
theorem tendsto_integral_of_binomial_phase_profile {K : ℕ → ℝ → ℝ} {d : ℝ} (hd : 0 < d)
    (hmeas : ∀ n, AEStronglyMeasurable (K n) volume)
    (hbound : ∀ n, ∀ᵐ s : ℝ, ‖K n s‖ ≤ Real.exp (-d * |s|) / 2)
    (hlim : ∀ᵐ s : ℝ, Tendsto (fun n ↦ K n s) atTop (𝓝 (-Real.exp (-d * |s|) / 2))) :
    Tendsto (fun n ↦ ∫ s : ℝ, K n s) atTop (𝓝 (-1 / d)) := by
  have hi : (∫ s : ℝ, -Real.exp (-d * |s|) / 2) = -1 / d := by
    rw [integral_div, integral_neg, integral_exp_neg_mul_abs hd]
    ring
  simpa only [hi] using tendsto_integral_of_dominated_convergence
    (fun s : ℝ ↦ Real.exp (-d * |s|) / 2) hmeas
    ((integrable_exp_neg_mul_abs hd).div_const 2) hbound hlim

/-- In the quartic model volume normalisation, the supplied phase profile gives the
strictly negative coefficient `-N/8`. This is a theorem about the supplied source;
no full-fibre approximation or feedback cancellation is inferred. -/
theorem tendsto_quartic_midpoint_source (N : ℕ) (hN : 0 < N) {K : ℕ → ℝ → ℝ}
    (hmeas : ∀ n, AEStronglyMeasurable (K n) volume)
    (hbound : ∀ n, ∀ᵐ s : ℝ, ‖K n s‖ ≤ Real.exp (-(4 : ℝ) * |s|) / 2)
    (hlim : ∀ᵐ s : ℝ, Tendsto (fun n ↦ K n s) atTop (𝓝 (-Real.exp (-(4 : ℝ) * |s|) / 2))) :
    Tendsto (fun n ↦ (N : ℝ) / 2 * ∫ s : ℝ, K n s) atTop (𝓝 (-(N : ℝ) / 8)) ∧
      -(N : ℝ) / 8 < 0 := by
  have h := (tendsto_integral_of_binomial_phase_profile (by norm_num : (0 : ℝ) < 4)
    hmeas hbound hlim).const_mul ((N : ℝ) / 2)
  refine ⟨?_, div_neg_of_neg_of_pos (neg_neg_of_pos (Nat.cast_pos.2 hN)) (by norm_num)⟩
  convert h using 1
  congr 1
  ring

end Posture.Balanced
