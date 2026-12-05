import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.BilinearForm.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Selling's reduction: the Voronoi cell of a lattice with an obtuse superbase

Let `e : ι → V` be a superbase of a lattice (`∑ i, e i = 0`, and dropping any one of the vectors
leaves a basis) and `Q` a positive definite quadratic form, and write `q i j = Q(e i, e j)` for the
Gram entries, so that `∑ j, q i j = 0`. The *conorms* are `p i j = - q i j`; the superbase
is *obtuse* when they are nonnegative off the diagonal. Every lattice vector is `∑ i, m i • e i`
with integer coefficients `m`, unique up to adding a constant.

**Selling's identity** writes the quadratic form through the conorms:
`Q(∑ m i e i) = (1/2) ∑_{i,j} p i j (m i - m j)²`.

**The Voronoi cell.** A point `z` lies in the Voronoi cell of the origin when
`2 Q(z, u) ≤ Q(u, u)` for every lattice vector `u`. With `ℓ i = Q(z, e i)` (so `∑ ℓ = 0`) this reads
`2 ∑ i, m i * ℓ i ≤ ∑_{i,j} m i m j q i j`. For an obtuse superbase it suffices to check the
partial sums `v_S = ∑_{i ∈ S} e i`, with inequality `2 ∑_{i ∈ S} ℓ i ≤ ∑_{i ∈ S} ∑_{j ∉ S} p i j`
(`= Q(v_S, v_S)`): the theorem `two_mul_sum_le_of_partial_sums` derives every other inequality,
with slack at least `(1/2) ∑_{i,j} p i j ((m i - m j)² - |m i - m j|)`. So the Voronoi cell has at
most the facets dual to the `2^{d+1} - 2` partial sums, and a vector with `|m i - m j| ≥ 2` for a
pair with `p i j > 0` is never a facet normal. In dimension two these are the six hexagon walls,
in dimension three the fourteen walls of the truncated octahedron.

The proof peels off the level sets `{i | m i ≥ t}`: each is a partial sum, and the pair `(i, j)`
is separated by exactly `|m i - m j|` of them.

These are the facts behind the stencil of the equal-volume cells: near a regular point the cells
are, to leading order, the Voronoi cells of the lattice for `D²F`, and every lattice
in dimension at most three has an obtuse superbase.

## Main statements

* `Posture.Laguerre.Selling.selling_identity`.
* `Posture.Laguerre.Selling.two_mul_sum_le_nat`: the level-set bound for nonnegative integer
  coefficients.
* `Posture.Laguerre.Selling.two_mul_sum_le_of_partial_sums`: the partial-sum inequalities
  imply the inequality of every lattice vector, with the explicit slack.
* `Posture.Laguerre.Selling.two_mul_sum_le_of_obtuse`: for an obtuse superbase the slack is
  nonnegative, so the Voronoi cell is cut out by the partial sums.
* `Posture.Laguerre.Selling.voronoi_of_partial_sums`: the same for a symmetric bilinear form
  on any real vector space: the partial-sum inequalities imply `2 B(x, u) ≤ B(u, u)` for every
  lattice vector `u`.
-/

open Finset

namespace Posture.Laguerre.Selling

variable {ι : Type*} [Fintype ι]

/-- **Selling's identity.** For a superbase (`∑ j, q i j = 0`) and any coefficients `m`,
`∑_{i,j} m i m j q i j = (1/2) ∑_{i,j} (- q i j) (m i - m j)²`. -/
theorem selling_identity {q : ι → ι → ℝ} (hsymm : ∀ i j, q i j = q j i)
    (hsum : ∀ i, ∑ j, q i j = 0) (m : ι → ℝ) :
    ∑ i, ∑ j, m i * m j * q i j = (1 / 2) * ∑ i, ∑ j, -q i j * (m i - m j) ^ 2 := by
  have hcol : ∀ j, ∑ i, q i j = 0 := fun j ↦ by simpa [hsymm] using hsum j
  have hexp : ∀ i j, -q i j * (m i - m j) ^ 2
      = 2 * (m i * m j * q i j) - m i ^ 2 * q i j - m j ^ 2 * q i j := fun i j ↦ by ring
  have h1 : ∑ i, ∑ j, m i ^ 2 * q i j = 0 := by
    simp [← Finset.mul_sum, hsum]
  have h2 : ∑ i, ∑ j, m j ^ 2 * q i j = 0 := by
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, hcol]
  simp_rw [hexp, Finset.sum_sub_distrib]
  rw [h1, h2]
  simp_rw [← Finset.mul_sum]
  ring

section LevelSets

variable [DecidableEq ι]

/-- A natural number is the number of levels `t ∈ [1, M]` below it. -/
lemma cast_eq_sum_levels {M a : ℕ} (ha : a ≤ M) :
    (a : ℝ) = ∑ t ∈ Icc 1 M, if t ≤ a then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Icc 1 M).filter (fun t ↦ t ≤ a) = Icc 1 a := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc]
    omega
  rw [this, Nat.card_Icc]
  simp

/-- The positive part of a difference of natural numbers counts the levels separating them. -/
lemma max_sub_eq_sum_levels {M a b : ℕ} (ha : a ≤ M) :
    max ((a : ℝ) - b) 0 = ∑ t ∈ Icc 1 M, if t ≤ a ∧ ¬t ≤ b then (1 : ℝ) else 0 := by
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
  have : (Icc 1 M).filter (fun t ↦ t ≤ a ∧ ¬t ≤ b) = Ioc b a := by
    ext t
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    omega
  rw [this, Nat.card_Ioc]
  rcases le_total b a with hba | hab
  · rw [Nat.cast_sub hba, max_eq_left (by simpa using hba)]
  · rw [Nat.sub_eq_zero_of_le hab, Nat.cast_zero, max_eq_right (by simpa using hab)]

/-- **Level sets.** If every partial sum satisfies
`2 ∑_{i ∈ S} ℓ i ≤ ∑_{i ∈ S} ∑_{j ∉ S} (- q i j)`, then for nonnegative integer coefficients `m`,
`2 ∑ i, m i ℓ i ≤ ∑_{i,j} (- q i j) max (m i - m j) 0`: the level sets `{i | t ≤ m i}` are partial
sums, and `(i, j)` is separated by `max (m i - m j) 0` of them. -/
theorem two_mul_sum_le_nat {q : ι → ι → ℝ} {ℓ : ι → ℝ}
    (hS : ∀ S : Finset ι, 2 * ∑ i ∈ S, ℓ i ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, -q i j) (m : ι → ℕ) :
    2 * ∑ i, (m i : ℝ) * ℓ i ≤ ∑ i, ∑ j, -q i j * max ((m i : ℝ) - m j) 0 := by
  set M := Finset.univ.sup m
  have hle : ∀ i, m i ≤ M := fun i ↦ Finset.le_sup (Finset.mem_univ i)
  let S : ℕ → Finset ι := fun t ↦ Finset.univ.filter (fun i ↦ t ≤ m i)
  have lhs : ∑ i, (m i : ℝ) * ℓ i = ∑ t ∈ Icc 1 M, ∑ i ∈ S t, ℓ i := by
    simp_rw [S, Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [cast_eq_sum_levels (hle i), Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    split_ifs <;> simp
  have rhs : ∑ t ∈ Icc 1 M, ∑ i ∈ S t, ∑ j ∈ (S t)ᶜ, -q i j
      = ∑ i, ∑ j, -q i j * max ((m i : ℝ) - m j) 0 := by
    have step : ∀ t, ∑ i ∈ S t, ∑ j ∈ (S t)ᶜ, -q i j
        = ∑ i, ∑ j, (if t ≤ m i ∧ ¬t ≤ m j then (1 : ℝ) else 0) * -q i j := by
      intro t
      simp only [S, Finset.compl_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases h1 : t ≤ m i
      · simp only [h1, true_and, ite_true]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs <;> simp
      · simp [h1]
    simp_rw [step]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [max_sub_eq_sum_levels (hle i), Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    ring
  rw [lhs, Finset.mul_sum, ← rhs]
  exact Finset.sum_le_sum fun t _ ↦ hS (S t)

/-- An integer is at most its square. -/
lemma int_abs_le_sq (z : ℤ) : |z| ≤ z ^ 2 := by
  rcases eq_or_ne z 0 with h | h
  · simp [h]
  · nlinarith [Int.one_le_abs h, sq_abs z, abs_nonneg z]

/-- **Selling's reduction of the Voronoi inequalities.** Let `q` be the Gram matrix of a superbase
(`∑ j, q i j = 0`) and `ℓ` a functional on it (`∑ ℓ = 0`) that satisfies the inequality of every
partial sum. Then for all integer coefficients `m`,
`2 ∑ i, m i ℓ i + (1/2) ∑_{i,j} (-q i j) ((m i - m j)² - |m i - m j|) ≤ ∑_{i,j} m i m j q i j`.
No sign of the conorms is needed here; for an obtuse superbase the slack term is nonnegative
(`two_mul_sum_le_of_obtuse`). -/
theorem two_mul_sum_le_of_partial_sums [Nonempty ι] {q : ι → ι → ℝ}
    (hsymm : ∀ i j, q i j = q j i) (hsum : ∀ i, ∑ j, q i j = 0) {ℓ : ι → ℝ}
    (hℓ : ∑ i, ℓ i = 0) (hS : ∀ S : Finset ι, 2 * ∑ i ∈ S, ℓ i ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, -q i j)
    (m : ι → ℤ) :
    2 * ∑ i, (m i : ℝ) * ℓ i
        + (1 / 2) * ∑ i, ∑ j, -q i j * (((m i : ℝ) - m j) ^ 2 - |(m i : ℝ) - m j|)
      ≤ ∑ i, ∑ j, (m i : ℝ) * m j * q i j := by
  -- shift the coefficients to nonnegative integers; both sides are invariant
  set c := Finset.univ.inf' Finset.univ_nonempty m
  have hc : ∀ i, c ≤ m i := fun i ↦ Finset.inf'_le _ (Finset.mem_univ i)
  set n : ι → ℕ := fun i ↦ (m i - c).toNat
  have hn : ∀ i, (n i : ℝ) = (m i : ℝ) - c := by
    intro i
    have h : ((n i : ℤ) : ℝ) = ((m i - c : ℤ) : ℝ) := by
      rw [show (n i : ℤ) = m i - c from Int.toNat_of_nonneg (sub_nonneg.2 (hc i))]
    push_cast at h
    exact h
  have hlin : ∑ i, (m i : ℝ) * ℓ i = ∑ i, (n i : ℝ) * ℓ i := by
    have : ∑ i, (n i : ℝ) * ℓ i = ∑ i, (m i : ℝ) * ℓ i - c * ∑ i, ℓ i := by
      simp_rw [hn, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum]
    rw [this, hℓ, mul_zero, sub_zero]
  have hdiff : ∀ i j, (n i : ℝ) - n j = (m i : ℝ) - m j := by
    intro i j
    rw [hn, hn]
    ring
  -- positive parts against absolute values, by the symmetry of q
  have hswap : ∑ i, ∑ j, -q i j * max ((n i : ℝ) - n j) 0
      = ∑ i, ∑ j, -q i j * max ((n j : ℝ) - n i) 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hsymm]
  have hpos : ∑ i, ∑ j, -q i j * max ((n i : ℝ) - n j) 0
      = (1 / 2) * ∑ i, ∑ j, -q i j * |(m i : ℝ) - m j| := by
    have h2 : 2 * ∑ i, ∑ j, -q i j * max ((n i : ℝ) - n j) 0
        = ∑ i, ∑ j, -q i j * |(m i : ℝ) - m j| := by
      rw [two_mul]
      nth_rewrite 2 [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← mul_add, ← hdiff, show (n j : ℝ) - n i = -((n i : ℝ) - n j) by ring,
        max_zero_add_max_neg_zero_eq_abs_self]
    linarith
  have hlev := two_mul_sum_le_nat hS n
  rw [selling_identity hsymm hsum, hlin]
  have hsplit : ∑ i, ∑ j, -q i j * (((m i : ℝ) - m j) ^ 2 - |(m i : ℝ) - m j|)
      = ∑ i, ∑ j, -q i j * ((m i : ℝ) - m j) ^ 2 - ∑ i, ∑ j, -q i j * |(m i : ℝ) - m j| := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hsplit]
  linarith

/-- **The Voronoi cell of a lattice with an obtuse superbase** is cut out by the partial sums:
if the conorms `- q i j` are nonnegative off the diagonal, the partial-sum inequalities imply
`2 ∑ i, m i ℓ i ≤ ∑_{i,j} m i m j q i j` for every integer `m`, that is `2 Q(z, u) ≤ Q(u, u)`
for every lattice vector `u = ∑ m i e i` when `ℓ i = Q(z, e i)`. -/
theorem two_mul_sum_le_of_obtuse [Nonempty ι] {q : ι → ι → ℝ}
    (hsymm : ∀ i j, q i j = q j i) (hsum : ∀ i, ∑ j, q i j = 0)
    (hobtuse : ∀ i j, i ≠ j → q i j ≤ 0) {ℓ : ι → ℝ} (hℓ : ∑ i, ℓ i = 0)
    (hS : ∀ S : Finset ι, 2 * ∑ i ∈ S, ℓ i ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, -q i j) (m : ι → ℤ) :
    2 * ∑ i, (m i : ℝ) * ℓ i ≤ ∑ i, ∑ j, (m i : ℝ) * m j * q i j := by
  have hslack : 0 ≤ ∑ i, ∑ j, -q i j * (((m i : ℝ) - m j) ^ 2 - |(m i : ℝ) - m j|) := by
    refine Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp
    · refine mul_nonneg (by linarith [hobtuse i j hij]) ?_
      have h := int_abs_le_sq (m i - m j)
      have hcast : (|(m i : ℝ) - m j| : ℝ) ≤ ((m i : ℝ) - m j) ^ 2 := by
        exact_mod_cast h
      linarith
  have := two_mul_sum_le_of_partial_sums hsymm hsum hℓ hS m
  linarith

end LevelSets

section Bilinear

variable [Nonempty ι] {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- **The Voronoi cell of a lattice with an obtuse superbase.** Let `B` be a symmetric bilinear
form and `e` a superbase (`∑ e = 0`) with `B (e i) (e j) ≤ 0` for `i ≠ j`. If `x` satisfies the
Voronoi inequality `2 B(x, v_S) ≤ B(v_S, v_S)` of every partial sum `v_S = ∑_{i ∈ S} e i`, then it
satisfies `2 B(x, u) ≤ B(u, u)` for every lattice vector `u = ∑ i, m i • e i`. For quadratic
weights `v u = B(u, u)/2` and linear costs, this says that the Laguerre cell of the origin is cut
out by the walls of the partial sums. -/
theorem voronoi_of_partial_sums (B : LinearMap.BilinForm ℝ E) (hB : ∀ u w, B u w = B w u)
    {e : ι → E} (he : ∑ i, e i = 0) (hobtuse : ∀ i j, i ≠ j → B (e i) (e j) ≤ 0) {x : E}
    (hS : ∀ S : Finset ι, 2 * B x (∑ i ∈ S, e i) ≤ B (∑ i ∈ S, e i) (∑ i ∈ S, e i))
    (m : ι → ℤ) :
    2 * B x (∑ i, (m i : ℝ) • e i) ≤ B (∑ i, (m i : ℝ) • e i) (∑ i, (m i : ℝ) • e i) := by
  classical
  set q : ι → ι → ℝ := fun i j ↦ B (e i) (e j) with hq
  have hsymm : ∀ i j, q i j = q j i := fun i j ↦ hB _ _
  have hsum : ∀ i, ∑ j, q i j = 0 := fun i ↦ by
    simp only [hq, ← map_sum, he, map_zero]
  have hℓ : ∑ i, B x (e i) = 0 := by
    simp only [← map_sum, he, map_zero]
  have hS' : ∀ S : Finset ι, 2 * ∑ i ∈ S, B x (e i) ≤ ∑ i ∈ S, ∑ j ∈ Sᶜ, -q i j := by
    intro S
    have h1 : B x (∑ i ∈ S, e i) = ∑ i ∈ S, B x (e i) := map_sum _ _ _
    have h2 : B (∑ i ∈ S, e i) (∑ i ∈ S, e i) = ∑ i ∈ S, ∑ j ∈ Sᶜ, -q i j := by
      have h3 : B (∑ i ∈ S, e i) (∑ i ∈ S, e i) = ∑ i ∈ S, ∑ j ∈ S, q i j := by
        simp only [hq, map_sum, LinearMap.sum_apply]
        rw [Finset.sum_comm]
      rw [h3]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hc := Finset.sum_add_sum_compl S (fun j ↦ q i j)
      rw [hsum i] at hc
      rw [Finset.sum_neg_distrib]
      linarith
    have := hS S
    rw [h1, h2] at this
    exact this
  have key := two_mul_sum_le_of_obtuse hsymm hsum hobtuse hℓ hS' m
  have hL : B x (∑ i, (m i : ℝ) • e i) = ∑ i, (m i : ℝ) * B x (e i) := by
    simp only [map_sum, map_smul, smul_eq_mul]
  have hR : B (∑ i, (m i : ℝ) • e i) (∑ i, (m i : ℝ) • e i)
      = ∑ i, ∑ j, (m i : ℝ) * m j * q i j := by
    simp only [hq, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hL, hR]
  exact key

end Bilinear

end Posture.Laguerre.Selling
