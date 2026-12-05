import Posture.EqualVolume.Balancing

/-!
# Jensen gaps at the pure powers

The equal-volume weights `f` are maximal exactly at the pure powers `k e_i` (Proposition 2.7).
So a convex combination of weights that puts positive weight on a site which is not a pure power
lies strictly below the weight of a pure power: a *Jensen gap*. With the Hölder domination bound
(`Posture.Balanced.eventually_lintegral_mul_softCell_le_exp`) this makes every such
weighted geometric mean of sections exponentially small against a pure power.

The second part is the arithmetic of the corner-to-barycentre Gram law,
which is not in the paper. At degree `k = m (n - 1)`, for a
monomial `z^v` of degree `n m` other than `z_j^{n m}`, the exponent vector
`m (n - 2) e_j + v` of `|z_j^k|² |z^v / z_j^{n m}|` is `2 ε` times the mixed edge site
`(k - 1) e_j + e_ℓ` plus nonnegative multiples of the pure powers, with total weight one and
`ε > 0`. Here `ℓ ≠ j` is any index with `v_ℓ ≥ 1`.

## Main statements

* `Posture.eqVolWeights_lt_of_isPurePower`: a site that is not a pure power has a strictly
  smaller weight than a pure power.
* `Posture.sum_mul_eqVolWeights_lt`: the Jensen gap.
* `Posture.cornerWeight_pos`, `Posture.cornerCoeff_nonneg`,
  `Posture.cornerWeight_add_sum_cornerCoeff`: the corner decomposition.
-/

open MeasureTheory Set

namespace Posture

section Gap

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}
  {ν : Measure (SimplexBoundary ι)} [Fact (3 ≤ Fintype.card ι)] [IsFiniteMeasure ν]
  [ν.IsOpenPosMeasure] [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν]
  [FacetHyperplaneNull ν]

/-- A site that is not a pure power has a strictly smaller weight than a pure power. -/
theorem eqVolWeights_lt_of_isPurePower {α γ : Site ι k} (hα : α.IsPurePower)
    (hγ : ¬γ.IsPurePower) : eqVolWeights ν γ < eqVolWeights ν α := by
  by_contra h
  exact hγ (forall_eqVolWeights_le_iff.1 fun β ↦
    ((forall_eqVolWeights_le_iff (ν := ν)).2 hα β).trans (not_lt.1 h))

/-- **Jensen gap at a pure power.** A convex combination of the weights that charges a site which
is not a pure power lies strictly below the weight of a pure power. -/
theorem sum_mul_eqVolWeights_lt {w : Site ι k → ℝ} (hw0 : ∀ c, 0 ≤ w c) (hw1 : ∑ c, w c = 1)
    {α γ : Site ι k} (hα : α.IsPurePower) (hγ : ¬γ.IsPurePower) (hwγ : 0 < w γ) :
    ∑ c, w c * eqVolWeights ν c < eqVolWeights ν α := by
  calc ∑ c, w c * eqVolWeights ν c < ∑ c, w c * eqVolWeights ν α :=
        Finset.sum_lt_sum
          (fun c _ ↦ mul_le_mul_of_nonneg_left ((forall_eqVolWeights_le_iff.2 hα) c) (hw0 c))
          ⟨γ, Finset.mem_univ γ, mul_lt_mul_of_pos_left (eqVolWeights_lt_of_isPurePower hα hγ) hwγ⟩
    _ = eqVolWeights ν α := by rw [← Finset.sum_mul, hw1, one_mul]

end Gap

section Corner

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The weight `ε = m (n - 2) / (2 (k - 1))` of the mixed edge site `(k - 1) e_j + e_ℓ` in the
corner decomposition, at degree `k = m (n - 1)`. -/
noncomputable def cornerWeight (n m : ℕ) : ℝ :=
  (m * (n - 2) : ℝ) / (2 * (m * (n - 1) - 1))

/-- The weight `λ_i` of the pure power `k e_i` in the corner decomposition of the exponent vector
`m (n - 2) e_j + v`: `k λ_i = (m (n - 2) [i = j] + v_i) / 2 - ε ((k - 1) [i = j] + [i = ℓ])`. -/
noncomputable def cornerCoeff (n m : ℕ) (v : ι → ℕ) (j ℓ i : ι) : ℝ :=
  (((if i = j then (m * (n - 2) : ℝ) else 0) + v i) / 2 -
    cornerWeight n m * ((if i = j then (m * (n - 1) - 1 : ℝ) else 0) + if i = ℓ then 1 else 0)) /
      (m * (n - 1))

variable {n m : ℕ}

/-- The degree `k = m (n - 1)` is at least two. -/
theorem two_le_mul_sub_one (hn : 3 ≤ n) (hm : 1 ≤ m) : (2 : ℝ) ≤ m * (n - 1) := by
  have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  nlinarith

/-- The mixed edge site has positive weight. -/
theorem cornerWeight_pos (hn : 3 ≤ n) (hm : 1 ≤ m) : 0 < cornerWeight n m := by
  have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk := two_le_mul_sub_one hn hm
  exact div_pos (by nlinarith) (by linarith)

/-- The mixed edge site has weight at most one half. -/
theorem cornerWeight_le_half (hn : 3 ≤ n) (hm : 1 ≤ m) : cornerWeight n m ≤ 1 / 2 := by
  have h1 : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hk := two_le_mul_sub_one hn hm
  rw [cornerWeight, div_le_div_iff₀ (by linarith) (by norm_num)]
  nlinarith

omit [Fintype ι] in
/-- **The corner decomposition reproduces the exponent vector**: `ε` times the mixed edge site
plus `λ_i` times the pure powers is half of `m (n - 2) e_j + v`. -/
theorem cornerWeight_mul_add_cornerCoeff (hn : 3 ≤ n) (hm : 1 ≤ m) (v : ι → ℕ) (j ℓ i : ι) :
    cornerWeight n m * ((if i = j then (m * (n - 1) - 1 : ℝ) else 0) + if i = ℓ then 1 else 0) +
      m * (n - 1) * cornerCoeff n m v j ℓ i =
      ((if i = j then (m * (n - 2) : ℝ) else 0) + v i) / 2 := by
  have hk := two_le_mul_sub_one hn hm
  rw [cornerCoeff, mul_div_cancel₀ _ (by linarith)]
  ring

omit [Fintype ι] in
/-- The pure powers have nonnegative weights. -/
theorem cornerCoeff_nonneg (hn : 3 ≤ n) (hm : 1 ≤ m) (v : ι → ℕ) {j ℓ : ι} (hjℓ : j ≠ ℓ)
    (hℓ : 1 ≤ v ℓ) (i : ι) : 0 ≤ cornerCoeff n m v j ℓ i := by
  have hk := two_le_mul_sub_one hn hm
  have hε := cornerWeight_le_half hn hm
  have hε0 := (cornerWeight_pos hn hm).le
  have hvi : (0 : ℝ) ≤ v i := Nat.cast_nonneg _
  refine div_nonneg ?_ (by linarith)
  by_cases hij : i = j
  · subst hij
    have hne : i ≠ ℓ := hjℓ
    have hk1 : (m * (n - 1) - 1 : ℝ) ≠ 0 := by linarith
    have hεk : cornerWeight n m * (m * (n - 1) - 1) = m * (n - 2) / 2 := by
      rw [cornerWeight]
      field_simp
    simp only [↓reduceIte, hne, add_zero]
    linarith
  · by_cases hiℓ : i = ℓ
    · subst hiℓ
      have h1 : (1 : ℝ) ≤ v i := by exact_mod_cast hℓ
      simp only [hij, ↓reduceIte, zero_add, mul_one]
      linarith
    · simp only [hij, hiℓ, ↓reduceIte, zero_add, add_zero, mul_zero, sub_zero]
      positivity

/-- **The corner decomposition has total weight one.** -/
theorem cornerWeight_add_sum_cornerCoeff (hn : 3 ≤ n) (hm : 1 ≤ m) {v : ι → ℕ}
    (hv : ∑ i, v i = n * m) (j ℓ : ι) :
    cornerWeight n m + ∑ i, cornerCoeff n m v j ℓ i = 1 := by
  have hk := two_le_mul_sub_one hn hm
  have hk0 : (m * (n - 1) : ℝ) ≠ 0 := by linarith
  have hsum : (∑ i, (v i : ℝ)) = n * m := by exact_mod_cast hv
  have hA : ∑ i, (if i = j then (m * (n - 2) : ℝ) else 0) = m * (n - 2) := by simp
  have hB : ∑ i, (if i = j then (m * (n - 1) - 1 : ℝ) else 0) = m * (n - 1) - 1 := by simp
  have hC : ∑ i, (if i = ℓ then (1 : ℝ) else 0) = 1 := by simp
  have hS : ∑ i, cornerCoeff n m v j ℓ i =
      ((m * (n - 2) + n * m) / 2 - cornerWeight n m * (m * (n - 1) - 1 + 1)) /
        (m * (n - 1)) := by
    simp_rw [cornerCoeff]
    rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div,
      Finset.sum_add_distrib, Finset.sum_add_distrib, hA, hB, hC, hsum]
  have h1 : (m * (n - 2) + n * m : ℝ) / 2 = m * (n - 1) := by ring
  rw [hS, h1, sub_add_cancel, sub_div, div_self hk0, mul_div_assoc, div_self hk0, mul_one]
  ring

end Corner

end Posture
