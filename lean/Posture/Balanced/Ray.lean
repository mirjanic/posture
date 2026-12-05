import Posture.Balanced.Backreaction

/-!
# Conditional complex ray asymptotics

At a fixed finite level, a polynomial relation gives a compensated numerator identity
`s_b * conj(s_a) = τ^m * (p + ∑ c_j φ_j) * |s_a|²`. If every error factor has a positive
Hölder gap at the limiting diagonal weights, its soft-cell mean is exponentially small.
The finite complex sum then gives the leading coefficient `p`, including its phase.

`ray_asymptotics_of_compensated_identity` derives integrability and the exact Gram identity
from measurable error factors, the compensated identity and pointwise Hölder domination.
It proves an eventual bound with constant `∑ j, ‖c_j‖`, convergence of
`G_ba / (G_aa * τ^m)` to `p`, and correlation rate `m - (f_a - f_b)/2` when `p ≠ 0`.
The weaker entry point `ray_asymptotics_of_holder_gaps` starts from the integrated identity.

All limits are along sequences with `t → ∞` and `‖τ‖ = exp(-t)`. The finite basis, error
support and power `m` are fixed; the result asserts no uniformity as the degree grows.
No nonzero-section or null-divisor assumption is used. The diagonal limits, algebraic
identity and domination certificates remain inputs, with no identification of the site
and skeleton spaces. For a block ray, `p` denotes the leading coefficient of `P_d^m`.
-/

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

/-- Removing the norm of `τ^m` removes its logarithmic action, independently of its phase. -/
theorem log_norm_div_pow_of_norm_eq_exp {x τ : ℂ} {t : ℝ} (m : ℕ)
    (hx : x ≠ 0) (hτ : ‖τ‖ = Real.exp (-t)) :
    Real.log ‖x / τ ^ m‖ = Real.log ‖x‖ + (m : ℝ) * t := by
  rw [norm_div, norm_pow, hτ, Real.log_div (norm_ne_zero_iff.2 hx)
    (pow_ne_zero m (Real.exp_ne_zero _)), Real.log_pow, Real.log_exp]
  ring

/-- A nonzero limit of the complex normalised amplitude fixes the logarithmic rate. -/
theorem tendsto_log_norm_div_of_tendsto_div_pow {t : ℕ → ℝ} {x τ : ℕ → ℂ}
    {p : ℂ} (m : ℕ) (ht : Tendsto t atTop atTop)
    (hτ : ∀ n, ‖τ n‖ = Real.exp (-t n)) (hp : p ≠ 0)
    (ha : Tendsto (fun n ↦ x n / τ n ^ m) atTop (𝓝 p)) :
    Tendsto (fun n ↦ Real.log ‖x n‖ / t n) atTop (𝓝 (-(m : ℝ))) := by
  have hlog : Tendsto (fun n ↦ Real.log ‖x n / τ n ^ m‖ / t n) atTop (𝓝 0) :=
    (ha.norm.log (norm_ne_zero_iff.2 hp)).div_atTop ht
  have hm : Tendsto (fun n ↦ Real.log ‖x n / τ n ^ m‖ / t n - (m : ℝ))
      atTop (𝓝 (-(m : ℝ))) := by
    simpa only [zero_sub] using hlog.sub_const (m : ℝ)
  refine hm.congr' ?_
  filter_upwards [ha.eventually_ne hp, ht.eventually_ne_atTop 0] with n hn htn
  have hxn : x n ≠ 0 := fun h0 ↦ hn (by simp [h0])
  rw [log_norm_div_pow_of_norm_eq_exp m hxn (hτ n)]
  field_simp
  ring

/-- An eventual exponential bound on the complex error implies convergence of the amplitude. -/
theorem tendsto_of_eventually_norm_sub_le_exp {x : ℕ → ℂ} {p : ℂ} {t : ℕ → ℝ}
    {δ K : ℝ} (ht : Tendsto t atTop atTop) (hδ : 0 < δ)
    (h : ∀ᶠ n in atTop, ‖x n - p‖ ≤ K * Real.exp (-(t n * δ))) :
    Tendsto x atTop (𝓝 p) := by
  have he : Tendsto (fun n ↦ K * Real.exp (-(t n * δ))) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp (ht.atTop_mul_const hδ)).const_mul K
  apply tendsto_iff_norm_sub_tendsto_zero.2
  exact squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) h he

variable {R : Type*}

/-- The diagonal normalisation contributes half the difference of the diagonal logarithms. -/
theorem log_norm_correlationMatrix_eq {G : Matrix R R ℂ} (hG : G.PosDef) (a b : R)
    (hab : G b a ≠ 0) :
    Real.log ‖correlationMatrix G b a‖ = Real.log ‖G b a / G a a‖ +
      (Real.log (G a a).re - Real.log (G b b).re) / 2 := by
  have hg (r : R) := Complex.pos_iff.1 (hG.diag_pos (i := r))
  have hr (r : R) : ((G r r).re : ℂ) = G r r := Complex.ext rfl (hg r).2
  have hn (r : R) : ‖G r r‖ = (G r r).re := by
    simpa only [Complex.norm_real, Real.norm_of_nonneg (hg r).1.le] using congrArg norm (hr r).symm
  simp only [correlationMatrix, norm_div, Complex.norm_real,
    Real.norm_of_nonneg (Real.sqrt_nonneg _), hn]
  have hprod : 0 < (G b b).re * (G a a).re := mul_pos (hg b).1 (hg a).1
  rw [Real.log_div (norm_ne_zero_iff.2 hab) (Real.sqrt_pos.2 hprod).ne',
    Real.log_div (norm_ne_zero_iff.2 hab) (hg a).1.ne', Real.log_sqrt hprod.le,
    Real.log_mul (hg b).1.ne' (hg a).1.ne']
  ring

/-- A nonzero complex ray amplitude and the diagonal limits give the correlation exponent. -/
theorem tendsto_neg_log_correlationMatrix_of_ray
    {G : ℕ → Matrix R R ℂ} {t : ℕ → ℝ} {θ : ℕ → R → ℝ} {f : R → ℝ}
    {τ : ℕ → ℂ} {p : ℂ} (a b : R) (m : ℕ)
    (hG : ∀ n, (G n).PosDef)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (ht : Tendsto t atTop atTop) (hlim : Tendsto θ atTop (𝓝 f))
    (hτ : ∀ n, ‖τ n‖ = Real.exp (-t n)) (hp : p ≠ 0)
    (ha : Tendsto (fun n ↦ (G n b a / G n a a) / τ n ^ m) atTop (𝓝 p)) :
    Tendsto (fun n ↦ -(Real.log ‖correlationMatrix (G n) b a‖ / t n))
      atTop (𝓝 ((m : ℝ) - (f a - f b) / 2)) := by
  have hx := tendsto_log_norm_div_of_tendsto_div_pow m ht hτ hp ha
  have hd := (((tendsto_pi_nhds.1 hlim) a).sub ((tendsto_pi_nhds.1 hlim) b)).div_const 2
  have hrate : Tendsto (fun n ↦ -(Real.log ‖G n b a / G n a a‖ / t n) -
      (θ n a - θ n b) / 2) atTop (𝓝 ((m : ℝ) - (f a - f b) / 2)) := by
    simpa only [neg_neg] using hx.neg.sub hd
  refine hrate.congr' ?_
  filter_upwards [ha.eventually_ne hp, ht.eventually_ne_atTop 0] with n hn htn
  have hba : G n b a ≠ 0 := fun h0 ↦ hn (by simp [h0])
  rw [log_norm_correlationMatrix_eq (hG n) a b hba, hθ, hθ, Real.log_exp, Real.log_exp]
  field_simp
  ring

/-- A compensated numerator identity gives the soft-cell identity even where `s_a = 0`. -/
theorem gramIntegrand_div_diag_eq_mul_softCell [Fintype R] [DecidableEq R]
    {G : Matrix R R ℂ} (hG : G.PosDef) (s : R → ℂ) (a b : R) {z : ℂ}
    (hnum : s b * star (s a) = z * (Complex.normSq (s a) : ℂ)) :
    gramIntegrand G s b a / G a a = z * (softCell G s a : ℂ) := by
  have hr : ((G a a).re : ℂ) = G a a :=
    Complex.ext rfl (Complex.pos_iff.1 (hG.diag_pos (i := a))).2
  rw [gramIntegrand, hnum, softCell, Complex.ofReal_div, Complex.ofReal_mul, hr]
  ring

section Means

variable [Fintype R] [DecidableEq R] {Ω : Type*} [MeasurableSpace Ω]
  {η : Measure Ω} {G : Matrix R R ℂ} {s : Ω → R → ℂ}

/-- The complex mean in the probability density given by a balanced soft cell. -/
noncomputable def softCellMean (η : Measure Ω) (G : Matrix R R ℂ) (s : Ω → R → ℂ)
    (a : R) (φ : Ω → ℂ) : ℂ :=
  (Fintype.card R : ℂ) * ∫ ω, φ ω * (softCell G (s ω) a : ℂ) ∂η

/-- Full balance integrates the compensated numerator identity into a Gram-ratio identity. -/
theorem softCellMean_eq_gram_ratio (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (a b : R) {z : Ω → ℂ}
    (hnum : ∀ ω, s ω b * star (s ω a) = z ω * (Complex.normSq (s ω a) : ℂ)) :
    softCellMean η G s a z = G b a / G a a := by
  have hpoint (ω : Ω) := gramIntegrand_div_diag_eq_mul_softCell hG (s ω) a b (hnum ω)
  unfold softCellMean
  simp_rw [← hpoint]
  rw [integral_div, ← mul_div_assoc, ← hbal b a]

/-- A balanced soft-cell mean preserves every complex constant. -/
theorem softCellMean_const (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (a : R) (p : ℂ) : softCellMean η G s a (fun _ ↦ p) = p := by
  let : Nonempty R := ⟨a⟩
  rw [softCellMean, integral_const_mul, integral_complex_ofReal,
    integral_softCell_eq_inv_card hG hbal a]
  push_cast
  field_simp

/-- Complex constant factors pass through the soft-cell mean. -/
theorem softCellMean_const_mul (a : R) (c : ℂ) (φ : Ω → ℂ) :
    softCellMean η G s a (fun ω ↦ c * φ ω) = c * softCellMean η G s a φ := by
  simp only [softCellMean, mul_assoc, integral_const_mul]
  ring

/-- The mean is additive on integrable weighted factors. -/
theorem softCellMean_add (a : R) {φ ψ : Ω → ℂ}
    (hφ : Integrable (fun ω ↦ φ ω * (softCell G (s ω) a : ℂ)) η)
    (hψ : Integrable (fun ω ↦ ψ ω * (softCell G (s ω) a : ℂ)) η) :
    softCellMean η G s a (fun ω ↦ φ ω + ψ ω) =
      softCellMean η G s a φ + softCellMean η G s a ψ := by
  simp only [softCellMean, add_mul, integral_add hφ hψ, mul_add]

/-- The mean of a finite integrable sum is the sum of its means, including empty sums. -/
theorem softCellMean_sum {J : Type*} [Fintype J] (a : R) {φ : J → Ω → ℂ}
    (hφ : ∀ j, Integrable (fun ω ↦ φ j ω * (softCell G (s ω) a : ℂ)) η) :
    softCellMean η G s a (fun ω ↦ ∑ j, φ j ω) = ∑ j, softCellMean η G s a (φ j) := by
  simp only [softCellMean, Finset.sum_mul]
  rw [integral_finsetSum _ (fun j _ ↦ hφ j), Finset.mul_sum]

/-- Full balance retains the leading constant and all complex coefficients in a finite sum. -/
theorem softCellMean_affine_sum {J : Type*} [Fintype J] (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (a : R) (p : ℂ) (coeff : J → ℂ) {φ : J → Ω → ℂ}
    (hφ : ∀ j, Integrable (fun ω ↦ φ j ω * (softCell G (s ω) a : ℂ)) η) :
    softCellMean η G s a (fun ω ↦ p + ∑ j, coeff j * φ j ω) =
      p + ∑ j, coeff j * softCellMean η G s a (φ j) := by
  have hc : Integrable (fun ω ↦ p * (softCell G (s ω) a : ℂ)) η :=
    ((integrable_softCell_of_balanced hG hbal a).ofReal).const_mul p
  have hci (j : J) : Integrable
      (fun ω ↦ (coeff j * φ j ω) * (softCell G (s ω) a : ℂ)) η := by
    simpa only [mul_assoc] using (hφ j).const_mul (coeff j)
  have hs : Integrable
      (fun ω ↦ (∑ j, coeff j * φ j ω) * (softCell G (s ω) a : ℂ)) η := by
    simpa only [Finset.sum_mul] using integrable_finsetSum Finset.univ (fun j _ ↦ hci j)
  rw [softCellMean_add a hc hs, softCellMean_const hG hbal a p, softCellMean_sum a hci]
  simp_rw [softCellMean_const_mul]

/-- The exact ray identity follows from integrable factors and the compensated section identity.
The prefactor may have any complex phase. -/
theorem gram_ratio_div_eq_of_compensated_identity {J : Type*} [Fintype J]
    (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (a b : R) {q p : ℂ} (hq : q ≠ 0) (coeff : J → ℂ) {φ : J → Ω → ℂ}
    (hφ : ∀ j, Integrable (fun ω ↦ φ j ω * (softCell G (s ω) a : ℂ)) η)
    (hnum : ∀ ω, s ω b * star (s ω a) =
      (q * (p + ∑ j, coeff j * φ j ω)) * (Complex.normSq (s ω a) : ℂ)) :
    (G b a / G a a) / q = p + ∑ j, coeff j * softCellMean η G s a (φ j) := by
  have h := softCellMean_eq_gram_ratio hG hbal a b hnum
  rw [softCellMean_const_mul, softCellMean_affine_sum hG hbal a p coeff hφ] at h
  rw [← h]
  field_simp

/-- The norm of a complex mean is bounded by the mean of the norm. -/
theorem enorm_softCellMean_le_lintegral (hG : G.PosDef) (a : R) (φ : Ω → ℂ) :
    ‖softCellMean η G s a φ‖ₑ ≤ (Fintype.card R : ℝ≥0∞) *
      ∫⁻ ω, ENNReal.ofReal (‖φ ω‖ * softCell G (s ω) a) ∂η := by
  rw [softCellMean, ← ofReal_norm, norm_mul, Complex.norm_natCast,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  simpa only [← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (softCell_nonneg hG _ a)] using
    enorm_integral_le_lintegral_enorm (μ := η) (fun ω ↦ φ ω * (softCell G (s ω) a : ℂ))

/-- A finite extended-integral bound gives the corresponding real bound for a complex mean. -/
theorem norm_softCellMean_le_of_lintegral_le (hG : G.PosDef) (a : R) (φ : Ω → ℂ)
    {B : ℝ} (hB : 0 ≤ B)
    (h : (Fintype.card R : ℝ≥0∞) *
      ∫⁻ ω, ENNReal.ofReal (‖φ ω‖ * softCell G (s ω) a) ∂η ≤ ENNReal.ofReal B) :
    ‖softCellMean η G s a φ‖ ≤ B := by
  apply (ENNReal.ofReal_le_ofReal_iff hB).1
  simpa only [ofReal_norm] using (enorm_softCellMean_le_lintegral hG a φ).trans h

/-- Hölder domination makes a measurable error factor integrable against a balanced soft cell.
No separate integrability or null-divisor hypothesis is needed. -/
theorem integrable_mul_softCell_of_domination (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (a : R) {φ : Ω → ℂ} (hφ : AEStronglyMeasurable φ η) {w : R → ℝ}
    (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1)
    (hdom : ∀ ω, ‖φ ω‖ * Complex.normSq (s ω a) ≤
      ∏ r, Complex.normSq (s ω r) ^ w r) :
    Integrable (fun ω ↦ φ ω * (softCell G (s ω) a : ℂ)) η := by
  let : Nonempty R := ⟨a⟩
  have hmeas (r : R) : AEMeasurable (fun ω ↦ ENNReal.ofReal (softCell G (s ω) r)) η :=
    (integrable_softCell_of_balanced hG hbal r).aemeasurable.ennreal_ofReal
  have hbound := lintegral_mul_softCell_le hG hmeas
    (fun r ↦ lintegral_softCell_eq_inv_card hG hbal r) hw0 hw1 hdom
  have hN0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := by simp
  have hfin : (∫⁻ ω, ENNReal.ofReal (‖φ ω‖ * softCell G (s ω) a) ∂η) < ⊤ := by
    by_contra hnot
    have htop := not_lt_top_iff.1 hnot
    rw [htop] at hbound
    simp [hN0] at hbound
  refine ⟨hφ.mul ((integrable_softCell_of_balanced hG hbal a).ofReal).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_enorm]
  simpa only [← ofReal_norm, norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (softCell_nonneg hG _ a)] using hfin

end Means

section Holder

variable [Fintype R] [DecidableEq R] [Nonempty R] {Ω : ℕ → Type*}
  [∀ n, MeasurableSpace (Ω n)] {η : ∀ n, Measure (Ω n)}
  {G : ℕ → Matrix R R ℂ} {s : ∀ n, Ω n → R → ℂ}
  {t : ℕ → ℝ} {θ : ℕ → R → ℝ} {f w : R → ℝ}

/-- A strict limiting Hölder gap bounds one complex error mean at every smaller rate. -/
theorem eventually_norm_softCellMean_le_exp (hG : ∀ n, (G n).PosDef)
    (hbal : ∀ n r r', G n r r' = Fintype.card R * ∫ ω, gramIntegrand (G n) (s n ω) r r' ∂η n)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (ht : Tendsto t atTop atTop) (hlim : Tendsto θ atTop (𝓝 f))
    (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) {a : R} {δ : ℝ}
    (hgap : δ < f a - ∑ r, w r * f r) {φ : ∀ n, Ω n → ℂ}
    (hdom : ∀ n ω, ‖φ n ω‖ * Complex.normSq (s n ω a) ≤
      ∏ r, Complex.normSq (s n ω r) ^ w r) :
    ∀ᶠ n in atTop, ‖softCellMean (η n) (G n) (s n) a (φ n)‖ ≤ Real.exp (-(t n * δ)) := by
  have hmeas (n) (r : R) :
      AEMeasurable (fun ω ↦ ENNReal.ofReal (softCell (G n) (s n ω) r)) (η n) :=
    (integrable_softCell_of_balanced (hG n) (hbal n) r).aemeasurable.ennreal_ofReal
  have h := eventually_lintegral_mul_softCell_le_exp hG hθ hmeas
    (fun r n ↦ lintegral_softCell_eq_inv_card (hG n) (hbal n) r) ht hlim hw0 hw1 hgap hdom
  filter_upwards [h] with n hn
  exact norm_softCellMean_le_of_lintegral_le (hG n) a (φ n) (Real.exp_pos _).le hn

/-- Finitely many error means share an eventual bound with the sum of coefficient norms. -/
theorem eventually_norm_sum_softCellMean_le_exp {J : Type*} [Fintype J]
    (hG : ∀ n, (G n).PosDef)
    (hbal : ∀ n r r', G n r r' = Fintype.card R * ∫ ω, gramIntegrand (G n) (s n ω) r r' ∂η n)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (ht : Tendsto t atTop atTop) (hlim : Tendsto θ atTop (𝓝 f))
    {W : J → R → ℝ} (hw0 : ∀ j r, 0 ≤ W j r) (hw1 : ∀ j, ∑ r, W j r = 1)
    {a : R} {δ : ℝ} (hgap : ∀ j, δ < f a - ∑ r, W j r * f r)
    (coeff : J → ℂ) {φ : ∀ n, J → Ω n → ℂ}
    (hdom : ∀ j n ω, ‖φ n j ω‖ * Complex.normSq (s n ω a) ≤
      ∏ r, Complex.normSq (s n ω r) ^ W j r) :
    ∀ᶠ n in atTop, ‖∑ j, coeff j * softCellMean (η n) (G n) (s n) a (φ n j)‖ ≤
      (∑ j, ‖coeff j‖) * Real.exp (-(t n * δ)) := by
  have hterm (j : J) := eventually_norm_softCellMean_le_exp hG hbal hθ ht hlim
    (hw0 j) (hw1 j) (hgap j) (hdom j)
  filter_upwards [Filter.eventually_all.2 hterm] with n hn
  refine (norm_sum_le _ _).trans ?_
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  simpa only [norm_mul] using mul_le_mul_of_nonneg_left (hn j) (norm_nonneg (coeff j))

/-- **Conditional ray law from an exact Gram identity.** Positive Hölder gaps give a quantitative
complex amplitude estimate, its nonzero leading coefficient and the correlation exponent. -/
theorem ray_asymptotics_of_holder_gaps {J : Type*} [Fintype J]
    (hG : ∀ n, (G n).PosDef)
    (hbal : ∀ n r r', G n r r' = Fintype.card R * ∫ ω, gramIntegrand (G n) (s n ω) r r' ∂η n)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (ht : Tendsto t atTop atTop) (hlim : Tendsto θ atTop (𝓝 f))
    {W : J → R → ℝ} (hw0 : ∀ j r, 0 ≤ W j r) (hw1 : ∀ j, ∑ r, W j r = 1)
    {a b : R} {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ j, δ < f a - ∑ r, W j r * f r)
    (coeff : J → ℂ) {φ : ∀ n, J → Ω n → ℂ}
    (hdom : ∀ j n ω, ‖φ n j ω‖ * Complex.normSq (s n ω a) ≤
      ∏ r, Complex.normSq (s n ω r) ^ W j r)
    {τ : ℕ → ℂ} (m : ℕ) {p : ℂ} (hp : p ≠ 0)
    (hτ : ∀ n, ‖τ n‖ = Real.exp (-t n))
    (hray : ∀ n, (G n b a / G n a a) / τ n ^ m =
      p + ∑ j, coeff j * softCellMean (η n) (G n) (s n) a (φ n j)) :
    (∀ᶠ n in atTop, ‖(G n b a / G n a a) / τ n ^ m - p‖ ≤
      (∑ j, ‖coeff j‖) * Real.exp (-(t n * δ))) ∧
    Tendsto (fun n ↦ (G n b a / G n a a) / τ n ^ m) atTop (𝓝 p) ∧
    Tendsto (fun n ↦ -(Real.log ‖correlationMatrix (G n) b a‖ / t n))
      atTop (𝓝 ((m : ℝ) - (f a - f b) / 2)) := by
  have hbound := eventually_norm_sum_softCellMean_le_exp hG hbal hθ ht hlim hw0 hw1 hgap coeff hdom
  have hrem : ∀ᶠ n in atTop, ‖(G n b a / G n a a) / τ n ^ m - p‖ ≤
      (∑ j, ‖coeff j‖) * Real.exp (-(t n * δ)) :=
    hbound.mono fun n hn ↦ by simpa only [hray, add_sub_cancel_left] using hn
  have ha := tendsto_of_eventually_norm_sub_le_exp ht hδ hrem
  exact ⟨hrem, ha, tendsto_neg_log_correlationMatrix_of_ray a b m hG hθ ht hlim hτ hp ha⟩

/-- **Conditional ray law from a pointwise numerator identity.** Measurability, the compensated
polynomial identity and positive Hölder gaps suffice: the Gram identity and integrability are
derived. The vanishing set of the reference section may have positive source measure. -/
theorem ray_asymptotics_of_compensated_identity {J : Type*} [Fintype J]
    (hG : ∀ n, (G n).PosDef)
    (hbal : ∀ n r r', G n r r' = Fintype.card R * ∫ ω, gramIntegrand (G n) (s n ω) r r' ∂η n)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (ht : Tendsto t atTop atTop) (hlim : Tendsto θ atTop (𝓝 f))
    {W : J → R → ℝ} (hw0 : ∀ j r, 0 ≤ W j r) (hw1 : ∀ j, ∑ r, W j r = 1)
    {a b : R} {δ : ℝ} (hδ : 0 < δ) (hgap : ∀ j, δ < f a - ∑ r, W j r * f r)
    (coeff : J → ℂ) {φ : ∀ n, J → Ω n → ℂ}
    (hmeas : ∀ n j, AEStronglyMeasurable (φ n j) (η n))
    (hdom : ∀ j n ω, ‖φ n j ω‖ * Complex.normSq (s n ω a) ≤
      ∏ r, Complex.normSq (s n ω r) ^ W j r)
    {τ : ℕ → ℂ} (m : ℕ) {p : ℂ} (hp : p ≠ 0)
    (hτ : ∀ n, ‖τ n‖ = Real.exp (-t n))
    (hnum : ∀ n ω, s n ω b * star (s n ω a) =
      (τ n ^ m * (p + ∑ j, coeff j * φ n j ω)) * (Complex.normSq (s n ω a) : ℂ)) :
    (∀ᶠ n in atTop, ‖(G n b a / G n a a) / τ n ^ m - p‖ ≤
      (∑ j, ‖coeff j‖) * Real.exp (-(t n * δ))) ∧
    Tendsto (fun n ↦ (G n b a / G n a a) / τ n ^ m) atTop (𝓝 p) ∧
    Tendsto (fun n ↦ -(Real.log ‖correlationMatrix (G n) b a‖ / t n))
      atTop (𝓝 ((m : ℝ) - (f a - f b) / 2)) := by
  have hint (n) (j : J) := integrable_mul_softCell_of_domination
    (hG n) (hbal n) a (hmeas n j) (hw0 j) (hw1 j) (hdom j n)
  have hτ0 (n) : τ n ≠ 0 := norm_pos_iff.1 ((hτ n).symm ▸ Real.exp_pos (-t n))
  have hray (n) := gram_ratio_div_eq_of_compensated_identity (hG n) (hbal n) a b
    (pow_ne_zero m (hτ0 n)) coeff (hint n) (hnum n)
  exact ray_asymptotics_of_holder_gaps hG hbal hθ ht hlim hw0 hw1 hδ hgap coeff hdom m hp hτ hray

end Holder

end Posture.Balanced
