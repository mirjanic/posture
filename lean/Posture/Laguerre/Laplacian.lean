import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Linarith

/-!
# Weighted graph Laplacians

For weights `w : A → A → ℝ` on a finite set of vertices, the weighted graph Laplacian with the
sign convention used here is `(J h)_a = ∑_b w a b * (h b - h a)`. The term `b = a` vanishes,
so this agrees with the sum over `b ≠ a`. For symmetric nonnegative weights,
`J` is negative semidefinite: `⟨h, J h⟩ = -½ ∑_{a,b} w a b (h a - h b)²`. If the graph of
positive weights is connected, then `⟨h, J h⟩` vanishes only for constant `h`. In
`EqualVolume/HardVolumes`, `J` is the derivative of the hard cell volumes at the equal-volume
weights; that statement is deferred.

## Main definitions

* `Posture.Laguerre.weightedLaplacian w`: the linear map `J`.

## Main statements

* `Posture.Laguerre.weightedLaplacian_const`: `J` annihilates constants.
* `Posture.Laguerre.sum_mul_weightedLaplacian`: the quadratic form of `J`.
* `Posture.Laguerre.sum_mul_weightedLaplacian_eq_zero_iff`: on a connected graph, the
  quadratic form vanishes only on constants.
-/

namespace Posture.Laguerre

/-- A function that is constant along the edges of a connected graph is constant. -/
theorem eq_of_forall_adj_of_connected {V : Type*} {G : SimpleGraph V} (hG : G.Connected)
    {h : V → ℝ} (hadj : ∀ a b, G.Adj a b → h a = h b) (a b : V) : h a = h b := by
  obtain ⟨p⟩ := hG.preconnected a b
  induction p with
  | nil => rfl
  | cons hab _ ih => exact (hadj _ _ hab).trans ih

variable {A : Type*} [Fintype A] [DecidableEq A]

/-- The weighted graph Laplacian `(J h)_a = ∑_b w a b * (h b - h a)`. With this sign convention,
it is negative semidefinite for nonnegative symmetric weights. It is the linear map
of the matrix `w - diag (∑_b w a b)`. -/
def weightedLaplacian (w : A → A → ℝ) : (A → ℝ) →ₗ[ℝ] A → ℝ :=
  (Matrix.of w - Matrix.diagonal fun a ↦ ∑ b, w a b).mulVecLin

/-- The weighted Laplacian in coordinates. -/
theorem weightedLaplacian_apply (w : A → A → ℝ) (h : A → ℝ) (a : A) :
    weightedLaplacian w h a = ∑ b, w a b * (h b - h a) := by
  simp [weightedLaplacian, Matrix.mulVec, dotProduct, Matrix.diagonal_apply, mul_sub,
    Finset.sum_mul]

/-- The weighted Laplacian annihilates constants. -/
theorem weightedLaplacian_const (w : A → A → ℝ) (t : ℝ) :
    weightedLaplacian w (fun _ ↦ t) = 0 := by
  ext a
  simp [weightedLaplacian_apply]

/-- The quadratic form of the weighted Laplacian of symmetric weights. -/
theorem sum_mul_weightedLaplacian {w : A → A → ℝ} (hw : ∀ a b, w a b = w b a) (h : A → ℝ) :
    ∑ a, h a * weightedLaplacian w h a = -(1 / 2) * ∑ a, ∑ b, w a b * (h a - h b) ^ 2 := by
  have hswap : ∑ a, ∑ b, w a b * h b ^ 2 = ∑ a, ∑ b, w a b * h a ^ 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by rw [hw]
  have hL : ∑ a, h a * weightedLaplacian w h a =
      ∑ a, ∑ b, w a b * (h a * h b) - ∑ a, ∑ b, w a b * h a ^ 2 := by
    simp only [weightedLaplacian_apply, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  have hS : ∑ a, ∑ b, w a b * (h a - h b) ^ 2 = ∑ a, ∑ b, w a b * h a ^ 2 -
      2 * ∑ a, ∑ b, w a b * (h a * h b) + ∑ a, ∑ b, w a b * h b ^ 2 := by
    simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hL, hS, hswap]
  ring

/-- The weighted Laplacian of symmetric nonnegative weights is negative semidefinite. -/
theorem sum_mul_weightedLaplacian_nonpos {w : A → A → ℝ} (hw : ∀ a b, w a b = w b a)
    (hw₀ : ∀ a b, 0 ≤ w a b) (h : A → ℝ) : ∑ a, h a * weightedLaplacian w h a ≤ 0 := by
  rw [sum_mul_weightedLaplacian hw]
  have : 0 ≤ ∑ a, ∑ b, w a b * (h a - h b) ^ 2 :=
    Finset.sum_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ mul_nonneg (hw₀ a b) (sq_nonneg _)
  linarith

/-- If the quadratic form vanishes, every weighted edge term vanishes. -/
theorem mul_sq_eq_zero_of_sum_mul_weightedLaplacian_eq_zero {w : A → A → ℝ}
    (hw : ∀ a b, w a b = w b a) (hw₀ : ∀ a b, 0 ≤ w a b) {h : A → ℝ}
    (h0 : ∑ a, h a * weightedLaplacian w h a = 0) (a b : A) : w a b * (h a - h b) ^ 2 = 0 := by
  rw [sum_mul_weightedLaplacian hw] at h0
  have hnn (a b : A) : 0 ≤ w a b * (h a - h b) ^ 2 := mul_nonneg (hw₀ a b) (sq_nonneg _)
  have hsum : ∑ a, ∑ b, w a b * (h a - h b) ^ 2 = 0 := by linarith
  exact (Finset.sum_eq_zero_iff_of_nonneg fun b _ ↦ hnn a b).1
    ((Finset.sum_eq_zero_iff_of_nonneg fun a _ ↦ Finset.sum_nonneg fun b _ ↦ hnn a b).1 hsum a
      (Finset.mem_univ a)) b (Finset.mem_univ b)

/-- If the graph of positive weights is connected, the quadratic form of the weighted Laplacian
vanishes exactly on the constants. So `J` is negative definite on the complement of the
constants. -/
theorem sum_mul_weightedLaplacian_eq_zero_iff {w : A → A → ℝ} (hw : ∀ a b, w a b = w b a)
    (hw₀ : ∀ a b, 0 ≤ w a b) (hconn : (SimpleGraph.fromRel fun a b ↦ 0 < w a b).Connected)
    {h : A → ℝ} : ∑ a, h a * weightedLaplacian w h a = 0 ↔ ∃ t : ℝ, h = fun _ ↦ t := by
  refine ⟨fun h0 ↦ ?_, fun ⟨t, ht⟩ ↦ by simp [ht, weightedLaplacian_const]⟩
  obtain ⟨a₀⟩ := hconn.nonempty
  refine ⟨h a₀, funext fun a ↦ eq_of_forall_adj_of_connected hconn (fun a b hab ↦ ?_) a a₀⟩
  rw [SimpleGraph.fromRel_adj] at hab
  have hpos : 0 < w a b := hab.2.elim id fun h' ↦ (hw a b).symm ▸ h'
  have := mul_sq_eq_zero_of_sum_mul_weightedLaplacian_eq_zero hw hw₀ h0 a b
  rw [mul_eq_zero, or_iff_right hpos.ne', pow_eq_zero_iff two_ne_zero, sub_eq_zero] at this
  exact this

end Posture.Laguerre
