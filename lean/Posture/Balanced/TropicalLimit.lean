import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Order.Lattice

/-!
# The tropical limit of a finite sum of exponentials

For finitely many exponents `x r t` converging to `x₀ r`,

  `-(1/t) log ∑_r exp(-t x r t) → min_r x₀ r`   as `t → ∞`.

This is the step that turns power laws in an adapted basis into power laws in any other basis
related to it by a change of basis with power-law coefficients. A diagonal entry of `A† H A`
is a sum of positive terms `|A_rα|² H_rr`, plus cross terms that the asymptotic orthogonality of
the adapted basis makes negligible. Its exponent is therefore the least exponent among the
terms: no cancellation can occur.

## Main statements

* `Posture.Balanced.tendsto_neg_log_sum_exp_div`: the tropical limit.
* `Posture.Balanced.tendsto_neg_log_mul_div`: a factor tending to a positive constant, or
  more generally one that is subexponential, does not change an exponent.
-/

open Filter Topology Finset

namespace Posture.Balanced

variable {R : Type*} [Fintype R] [Nonempty R]

/-- The sum of `exp(-t x_r)` is at least its largest term, `exp(-t min x)`. -/
theorem exp_neg_mul_inf'_le_sum (x : R → ℝ) (t : ℝ) :
    Real.exp (-t * univ.inf' univ_nonempty x) ≤ ∑ r, Real.exp (-t * x r) := by
  obtain ⟨r, -, hr⟩ := univ.exists_mem_eq_inf' univ_nonempty x
  rw [hr]
  exact single_le_sum (f := fun r ↦ Real.exp (-t * x r)) (fun _ _ ↦ (Real.exp_pos _).le)
    (mem_univ r)

/-- For `t ≥ 0` the sum of `exp(-t x_r)` is at most `N` times its largest term. -/
theorem sum_le_card_mul_exp (x : R → ℝ) {t : ℝ} (ht : 0 ≤ t) :
    ∑ r, Real.exp (-t * x r) ≤ Fintype.card R * Real.exp (-t * univ.inf' univ_nonempty x) := by
  calc ∑ r, Real.exp (-t * x r) ≤ ∑ _r : R, Real.exp (-t * univ.inf' univ_nonempty x) :=
        sum_le_sum fun r _ ↦ Real.exp_le_exp.2 <| by
          nlinarith [univ.inf'_le x (mem_univ r)]
    _ = _ := by simp

/-- **Tropical limit.** If `x r t → x₀ r` for each of finitely many `r`, then
`-(1/t) log ∑_r exp(-t x r t) → min_r x₀ r` as `t → ∞`. -/
theorem tendsto_neg_log_sum_exp_div {x : R → ℝ → ℝ} {x₀ : R → ℝ}
    (hx : ∀ r, Tendsto (x r) atTop (𝓝 (x₀ r))) :
    Tendsto (fun t ↦ -Real.log (∑ r, Real.exp (-t * x r t)) / t) atTop
      (𝓝 (univ.inf' univ_nonempty x₀)) := by
  have hm : Tendsto (fun t ↦ univ.inf' univ_nonempty fun r ↦ x r t) atTop
      (𝓝 (univ.inf' univ_nonempty x₀)) :=
    Tendsto.finset_inf'_nhds_apply univ_nonempty fun r _ ↦ hx r
  have hlow : Tendsto (fun t ↦ (univ.inf' univ_nonempty fun r ↦ x r t) -
      Real.log (Fintype.card R) / t) atTop (𝓝 (univ.inf' univ_nonempty x₀)) := by
    simpa using hm.sub (tendsto_const_nhds.div_atTop tendsto_id)
  have hN : (0 : ℝ) < Fintype.card R := Nat.cast_pos.2 Fintype.card_pos
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hm ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hpos : 0 < ∑ r, Real.exp (-t * x r t) :=
      sum_pos (fun r _ ↦ Real.exp_pos _) univ_nonempty
    have hlog := Real.log_le_log hpos (sum_le_card_mul_exp (fun r ↦ x r t) ht.le)
    rw [Real.log_mul hN.ne' (Real.exp_pos _).ne', Real.log_exp] at hlog
    rw [le_div_iff₀ ht, sub_mul, div_mul_cancel₀ _ ht.ne']
    linarith
  · filter_upwards [eventually_gt_atTop 0] with t ht
    have hlog := Real.log_le_log (Real.exp_pos _) (exp_neg_mul_inf'_le_sum (fun r ↦ x r t) t)
    rw [Real.log_exp] at hlog
    rw [div_le_iff₀ ht]
    linarith

/-- **Subexponential factors do not change an exponent.** If `g t > 0` with `log g t / t → 0`
and `-log h t / t → e`, then `-log (g t * h t) / t → e`. In the paper, `H_αα G_αα → 1` makes the
exponents of `H` and `G` agree (equation (4.8) of the paper). -/
theorem tendsto_neg_log_mul_div {g h : ℝ → ℝ} {e : ℝ} (hg : ∀ᶠ t in atTop, 0 < g t)
    (hh : ∀ᶠ t in atTop, 0 < h t) (hg0 : Tendsto (fun t ↦ Real.log (g t) / t) atTop (𝓝 0))
    (he : Tendsto (fun t ↦ -Real.log (h t) / t) atTop (𝓝 e)) :
    Tendsto (fun t ↦ -Real.log (g t * h t) / t) atTop (𝓝 e) := by
  have := he.sub hg0
  rw [sub_zero] at this
  refine this.congr' ?_
  filter_upwards [hg, hh] with t hgt hht
  rw [Real.log_mul hgt.ne' hht.ne']
  ring

end Posture.Balanced
