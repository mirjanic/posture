import Posture.Balanced.Sizes
import Mathlib.MeasureTheory.Integral.MeanInequalities

/-!
# Hölder domination for soft cells

The diagonal of the balanced equation says that each soft cell `a_r = |s_r|² / (G_rr · s†G⁻¹s)`
has mass `1/N`. Hölder's inequality then bounds every weighted geometric mean of soft cells:
for weights `w ≥ 0` with `∑ w = 1`, `N ∫ ∏_r a_r^{w_r} ≤ 1`. In terms of the sections, a function
`b` with `b · |s_α|² ≤ ∏_r |s_r|^{2 w_r}` has mean at most `∏_r (G_rr / G_αα)^{w_r}` in the
probability measure `N a_α dη`. With `G_rr = exp(t θ_r)` this is `exp(-t (θ_α - ∑_r w_r θ_r))`:
the mean is exponentially small as soon as the weights at the limit have a *Jensen gap*
`f_α - ∑_r w_r f_r > 0`.

This is the only analytic step in the weights-only asymptotics of off-diagonal Gram entries,
which are not in the paper: on `X_τ = {∏ z_i = τ P}` a ray pair
has `G_βα / G_αα = τ^m ⟨(P / z_j^n)^m⟩_α`, and each non-leading monomial of `P^m` is such a `b`.
Nothing about monomials or hypersurfaces enters here.

## Main statements

* `Posture.Balanced.mul_softCell_le_prod`: the pointwise bound,
  `b · a_α ≤ ∏_r (G_rr / G_αα)^{w_r} · ∏_r a_r^{w_r}`.
* `Posture.Balanced.lintegral_prod_softCell_rpow_le`: Hölder, `∫ ∏_r a_r^{w_r} ≤ 1/N`.
* `Posture.Balanced.lintegral_mul_softCell_le`: the domination bound for one Gram matrix.
* `Posture.Balanced.eventually_lintegral_mul_softCell_le_exp`: exponential decay at every
  rate below the Jensen gap, along Gram exponents converging to `f`.
-/

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

section Pointwise

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- **Pointwise domination.** If `b · |s_α|² ≤ ∏_r |s_r|^{2 w_r}` for weights `w ≥ 0` with
`∑ w = 1`, then `b` times the soft cell of `α` is at most `∏_r (G_rr / G_αα)^{w_r}` times the
weighted geometric mean of the soft cells. -/
theorem mul_softCell_le_prod {G : Matrix R R ℂ} (hG : G.PosDef) (s : R → ℂ) {w : R → ℝ}
    (hw1 : ∑ r, w r = 1) {α : R} {b : ℝ}
    (hb : b * Complex.normSq (s α) ≤ ∏ r, Complex.normSq (s r) ^ w r) :
    b * softCell G s α ≤
      (∏ r, ((G r r).re / (G α α).re) ^ w r) * ∏ r, softCell G s r ^ w r := by
  have hg : ∀ r, 0 < (G r r).re := fun r ↦ (Complex.pos_iff.1 (hG.diag_pos (i := r))).1
  have hq : 0 ≤ (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re := hG.inv.posSemidef.re_dotProduct_nonneg s
  set q := (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re with hqdef
  have hsoft : ∀ r, softCell G s r = Complex.normSq (s r) / ((G r r).re * q) := fun r ↦ rfl
  rcases hq.eq_or_lt with hq0 | hqpos
  · -- `q = 0`: every soft cell vanishes
    have h0 : ∀ r, softCell G s r = 0 := fun r ↦ by rw [hsoft, ← hq0, mul_zero, div_zero]
    rw [h0 α, mul_zero]
    refine mul_nonneg (prod_nonneg fun r _ ↦ Real.rpow_nonneg (div_nonneg (hg r).le (hg α).le) _)
      (prod_nonneg fun r _ ↦ ?_)
    rw [h0 r]
    exact Real.rpow_nonneg le_rfl _
  · have hK : ∏ r, ((G r r).re / (G α α).re) ^ w r = (∏ r, (G r r).re ^ w r) / (G α α).re := by
      simp_rw [Real.div_rpow (hg _).le (hg α).le, prod_div_distrib]
      rw [← Real.rpow_sum_of_pos (hg α), hw1, Real.rpow_one]
    have hS : ∏ r, softCell G s r ^ w r =
        (∏ r, Complex.normSq (s r) ^ w r) / ((∏ r, (G r r).re ^ w r) * q) := by
      simp_rw [hsoft, Real.div_rpow (Complex.normSq_nonneg _) (mul_nonneg (hg _).le hq),
        Real.mul_rpow (hg _).le hq, prod_div_distrib, prod_mul_distrib]
      rw [← Real.rpow_sum_of_pos hqpos, hw1, Real.rpow_one]
    have hP : 0 < ∏ r, (G r r).re ^ w r := prod_pos fun r _ ↦ Real.rpow_pos_of_pos (hg r) _
    have hgq : 0 < (G α α).re * q := mul_pos (hg α) hqpos
    rw [hK, hS, hsoft α, ← mul_div_assoc, div_mul_div_comm,
      div_le_div_iff₀ hgq (mul_pos (hg α) (mul_pos hP hqpos))]
    nlinarith [mul_le_mul_of_nonneg_right hb (mul_pos hP hgq).le]

/-- A soft cell is nonnegative. -/
theorem softCell_nonneg {G : Matrix R R ℂ} (hG : G.PosDef) (s : R → ℂ) (r : R) :
    0 ≤ softCell G s r :=
  div_nonneg (Complex.normSq_nonneg _) (mul_nonneg
    (Complex.pos_iff.1 (hG.diag_pos (i := r))).1.le (hG.inv.posSemidef.re_dotProduct_nonneg s))

end Pointwise

section Integral

variable {R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] {Ω : Type*} [MeasurableSpace Ω]
  {η : Measure Ω} {G : Matrix R R ℂ} {s : Ω → R → ℂ} {w : R → ℝ}

/-- **Hölder for soft cells.** If every soft cell has mass `1/N` (the diagonal of the balanced
equation), then every weighted geometric mean of the soft cells, with weights `w ≥ 0` summing to
one, has integral at most `1/N`. -/
theorem lintegral_prod_softCell_rpow_le
    (hmeas : ∀ r, AEMeasurable (fun ω ↦ ENNReal.ofReal (softCell G (s ω) r)) η)
    (hbal : ∀ r, ∫⁻ ω, ENNReal.ofReal (softCell G (s ω) r) ∂η = (Fintype.card R : ℝ≥0∞)⁻¹)
    (hw0 : ∀ r, 0 ≤ w r) (hw1 : ∑ r, w r = 1) :
    ∫⁻ ω, ∏ r, ENNReal.ofReal (softCell G (s ω) r) ^ w r ∂η ≤ (Fintype.card R : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.lintegral_prod_norm_pow_le univ (fun r _ ↦ hmeas r) hw1
    fun r _ ↦ hw0 r).trans_eq ?_
  have hN : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 Fintype.card_pos
  have hc : (Fintype.card R : ℝ≥0∞)⁻¹ = ENNReal.ofReal ((Fintype.card R : ℝ)⁻¹) := by
    rw [ENNReal.ofReal_inv_of_pos hN, ENNReal.ofReal_natCast]
  simp_rw [hbal, hc, ENNReal.ofReal_rpow_of_nonneg (inv_nonneg.2 hN.le) (hw0 _)]
  rw [← ENNReal.ofReal_prod_of_nonneg fun r _ ↦ Real.rpow_nonneg (inv_nonneg.2 hN.le) _,
    ← Real.rpow_sum_of_pos (inv_pos.2 hN), hw1, Real.rpow_one]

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
  have hg : ∀ r, 0 < (G r r).re := fun r ↦ (Complex.pos_iff.1 (hG.diag_pos (i := r))).1
  set K := ∏ r, ((G r r).re / (G α α).re) ^ w r with hK
  have hK0 : 0 ≤ K := prod_nonneg fun r _ ↦ Real.rpow_nonneg (div_nonneg (hg r).le (hg α).le) _
  have hpt : ∀ ω, ENNReal.ofReal (b ω * softCell G (s ω) α) ≤
      ENNReal.ofReal K * ∏ r, ENNReal.ofReal (softCell G (s ω) r) ^ w r := fun ω ↦ by
    have hnn : ∀ r, 0 ≤ softCell G (s ω) r := softCell_nonneg hG (s ω)
    refine (ENNReal.ofReal_le_ofReal (mul_softCell_le_prod hG (s ω) hw1 (hb ω))).trans_eq ?_
    rw [ENNReal.ofReal_mul hK0, ENNReal.ofReal_prod_of_nonneg fun r _ ↦ Real.rpow_nonneg (hnn r) _]
    simp_rw [ENNReal.ofReal_rpow_of_nonneg (hnn _) (hw0 _)]
  have hN0 : (Fintype.card R : ℝ≥0∞) ≠ 0 := by simp
  calc Fintype.card R * ∫⁻ ω, ENNReal.ofReal (b ω * softCell G (s ω) α) ∂η
      ≤ Fintype.card R * ∫⁻ ω, ENNReal.ofReal K *
          ∏ r, ENNReal.ofReal (softCell G (s ω) r) ^ w r ∂η := by
        gcongr with ω
        exact hpt ω
    _ = Fintype.card R * (ENNReal.ofReal K *
          ∫⁻ ω, ∏ r, ENNReal.ofReal (softCell G (s ω) r) ^ w r ∂η) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ ≤ Fintype.card R * (ENNReal.ofReal K * (Fintype.card R : ℝ≥0∞)⁻¹) := by
        gcongr
        exact lintegral_prod_softCell_rpow_le hmeas hbal hw0 hw1
    _ = ENNReal.ofReal K := by
        rw [mul_comm (ENNReal.ofReal K), ← mul_assoc,
          ENNReal.mul_inv_cancel hN0 (ENNReal.natCast_ne_top _), one_mul]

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
  have hgap : Tendsto (fun n ↦ θ n α - ∑ r, w r * θ n r) atTop
      (𝓝 (f α - ∑ r, w r * f r)) :=
    ((tendsto_pi_nhds.1 hlim) α).sub
      (tendsto_finsetSum _ fun r _ ↦ ((tendsto_pi_nhds.1 hlim) r).const_mul (w r))
  filter_upwards [hgap.eventually_const_lt hδ, ht.eventually_ge_atTop 0] with n hn htn
  refine (lintegral_mul_softCell_le (hG n) (hmeas n) (fun r ↦ hbal r n) hw0 hw1 (hb n)).trans ?_
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : ∑ r, t n * θ n r * w r = t n * ∑ r, w r * θ n r := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun r _ ↦ by ring
  have h2 : ∑ r, t n * θ n α * w r = t n * θ n α := by
    rw [← Finset.mul_sum, hw1, mul_one]
  have hprod : ∏ r, ((G n r r).re / (G n α α).re) ^ w r =
      Real.exp (-(t n * (θ n α - ∑ r, w r * θ n r))) := by
    simp_rw [hθ, ← Real.exp_sub, ← Real.exp_mul]
    rw [← Real.exp_sum]
    congr 1
    simp_rw [sub_mul, Finset.sum_sub_distrib, h1, h2]
    ring
  rw [hprod]
  exact Real.exp_le_exp.2 (by nlinarith)

end Limit

end Posture.Balanced
