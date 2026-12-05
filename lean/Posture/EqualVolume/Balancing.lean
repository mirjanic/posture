import Posture.EqualVolume.Walls

/-!
# Balancing

Moving a unit of exponent from a larger entry of a site to an entry smaller by at least two
lowers the equal-volume weight strictly. So the normalised weights vanish exactly at the most
balanced sites and are maximal exactly at the pure powers. This is Proposition 2.7 of the
paper.

The move `β = α - e_i + e_j` with `m = α_i - α_j ≥ 2` writes `β` as the convex combination
`(1 - 1/m) α + (1/m) σ_{ij} α`. The weights of `α` and `σ_{ij} α` agree (equation (2.14)), so
`f_β ≥ f_α` would put `c^f_β` above a convex combination of two other costs, against
non-domination.

## Main statements

* `Posture.eqVolWeights_lt_of_add_single`: the strict decrease.
* `Posture.eqVolWeights_eq_zero_iff`: the zeros are the most balanced sites.
* `Posture.forall_eqVolWeights_le_iff`: the maxima are the pure powers.
-/

open MeasureTheory Set

namespace Posture

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- The move `β = α - e_i + e_j` with `m = α_i - α_j` is the convex combination
`(1 - 1/m) α + (1/m) σ_{ij} α`. -/
theorem apply_eq_convexComb_of_add_single {α β : Site ι k} {i j : ι} (hij : α j + 2 ≤ α i)
    (hβ : ⇑β + Pi.single i 1 = ⇑α + Pi.single j 1) (l : ι) :
    (β l : ℝ) = (1 - 1 / ((α i : ℝ) - α j)) * α l +
      1 / ((α i : ℝ) - α j) * (Equiv.swap i j • α) l := by
  have hne : i ≠ j := by rintro rfl; omega
  have hm : (α i : ℝ) - α j ≠ 0 := by
    have : (α j : ℝ) + 2 ≤ α i := by exact_mod_cast hij
    linarith
  have hl := congr_fun hβ l
  rcases eq_or_ne l i with rfl | hli
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hne] at hl
    have h' : (β l : ℝ) = α l - 1 := by
      have : ((β l + 1 : ℕ) : ℝ) = α l := by rw [hl]; simp
      push_cast at this; linarith
    rw [h', Site.swap_smul_apply_left]
    field_simp
    ring
  rcases eq_or_ne l j with rfl | hlj
  · simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hli] at hl
    have h' : (β l : ℝ) = α l + 1 := by
      have : (β l : ℝ) = ((α l + 1 : ℕ) : ℝ) := by rw [← hl]; simp
      push_cast at this; linarith
    rw [h', Site.swap_smul_apply_right]
    field_simp
    ring
  · simp only [Pi.add_apply, Pi.single_eq_of_ne hli, Pi.single_eq_of_ne hlj, add_zero] at hl
    rw [hl, Site.swap_smul_apply_of_ne α hli hlj]
    ring

/-- The entry `i` of the moved site is one less than that of `α`. -/
theorem apply_add_one_of_add_single {α β : Site ι k} {i j : ι} (hij : i ≠ j)
    (hβ : ⇑β + Pi.single i 1 = ⇑α + Pi.single j 1) : β i + 1 = α i := by
  simpa [hij] using congr_fun hβ i

/-- The moved site differs from `α` and from `σ_{ij} α`. -/
theorem ne_and_ne_of_add_single {α β : Site ι k} {i j : ι} (hij : α j + 2 ≤ α i)
    (hβ : ⇑β + Pi.single i 1 = ⇑α + Pi.single j 1) : β ≠ α ∧ β ≠ Equiv.swap i j • α := by
  have hne : i ≠ j := by rintro rfl; omega
  have hβi := apply_add_one_of_add_single hne hβ
  refine ⟨fun h ↦ by rw [h] at hβi; omega, fun h ↦ ?_⟩
  have := congr_arg (· i) h
  simp only [Site.swap_smul_apply_left] at this
  omega

variable {ν : Measure (SimplexBoundary ι)} [Fact (3 ≤ Fintype.card ι)] [IsFiniteMeasure ν]
  [ν.IsOpenPosMeasure] [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν]
  [FacetHyperplaneNull ν]

/-- **Balancing** (Proposition 2.7 of the paper). If `α_i ≥ α_j + 2` and the site
`β = α - e_i + e_j` is allowed, then `f_β < f_α`. -/
theorem eqVolWeights_lt_of_add_single {α β : Site ι k} {i j : ι} (hij : α j + 2 ≤ α i)
    (hβ : ⇑β + Pi.single i 1 = ⇑α + Pi.single j 1) : eqVolWeights ν β < eqVolWeights ν α := by
  obtain ⟨hβα, hβσ⟩ := ne_and_ne_of_add_single hij hβ
  have hm : (2 : ℝ) ≤ (α i : ℝ) - α j := by
    have : (α j : ℝ) + 2 ≤ α i := by exact_mod_cast hij
    linarith
  by_contra hle
  rw [not_lt] at hle
  refine (isEqualVolume_eqVolWeights (ν := ν)).not_forall_le_wcost hβα hβσ
    (t := 1 / ((α i : ℝ) - α j)) (by positivity) (by rw [div_le_one (by linarith)]; linarith)
    fun y ↦ ?_
  rw [wcost_apply, wcost_apply, wcost_apply, cost_combo (apply_eq_convexComb_of_add_single hij hβ),
    isSymmetric_eqVolWeights]
  linarith

/-- A site that is not most balanced has a site of smaller weight. -/
theorem exists_eqVolWeights_lt_of_not_isMostBalanced {α : Site ι k} (h : ¬α.IsMostBalanced) :
    ∃ β : Site ι k, eqVolWeights ν β < eqVolWeights ν α := by
  obtain ⟨ℓ, hℓ⟩ := α.exists_eq_zero
  obtain ⟨i, j, hi, hj, hij⟩ := Site.exists_add_two_le_of_not_isMostBalanced h hℓ
  obtain ⟨β, hβ⟩ := Site.exists_add_single_eq (by omega) hℓ hi.symm hj.symm
  exact ⟨β, eqVolWeights_lt_of_add_single hij hβ⟩

/-- A site that is not a pure power has a site of larger weight. -/
theorem exists_lt_eqVolWeights_of_not_isPurePower {α : Site ι k} (h : ¬α.IsPurePower) :
    ∃ β : Site ι k, eqVolWeights ν α < eqVolWeights ν β := by
  obtain ⟨i, hi⟩ := α.exists_forall_le
  obtain ⟨j, hji, hj⟩ := Site.exists_pos_of_not_isPurePower h i
  obtain ⟨ℓ, hℓ⟩ := α.exists_eq_zero
  have hℓj : ℓ ≠ j := by rintro rfl; omega
  have hℓi : ℓ ≠ i := by rintro rfl; have := hi j; omega
  obtain ⟨β, hβ⟩ := Site.exists_add_single_eq hj hℓ hℓj hℓi
  have h1 := congr_fun hβ i
  have h2 := congr_fun hβ j
  simp only [Pi.add_apply, Pi.single_eq_same, Pi.single_eq_of_ne hji,
    Pi.single_eq_of_ne hji.symm, add_zero] at h1 h2
  exact ⟨β, eqVolWeights_lt_of_add_single (by have := hi j; omega) hβ.symm⟩

/-- Sites in one orbit have the same weight (equation (2.14)). -/
theorem eqVolWeights_eq_of_smul_eq {α β : Site ι k} {σ : Equiv.Perm ι} (h : σ • α = β) :
    eqVolWeights ν β = eqVolWeights ν α :=
  h ▸ isSymmetric_eqVolWeights σ α

/-- The normalised equal-volume weights vanish exactly at the most balanced sites
(Proposition 2.7 of the paper). -/
theorem eqVolWeights_eq_zero_iff {α : Site ι k} : eqVolWeights ν α = 0 ↔ α.IsMostBalanced := by
  obtain ⟨α₀, hα₀⟩ := exists_eqVolWeights_eq_zero (ν := ν) (k := k)
  have hbal₀ : α₀.IsMostBalanced := by
    by_contra h
    obtain ⟨β, hβ⟩ := exists_eqVolWeights_lt_of_not_isMostBalanced (ν := ν) h
    linarith [eqVolWeights_nonneg (ν := ν) β]
  constructor
  · intro h0
    by_contra h
    obtain ⟨β, hβ⟩ := exists_eqVolWeights_lt_of_not_isMostBalanced (ν := ν) h
    linarith [eqVolWeights_nonneg (ν := ν) β]
  · intro hbal
    obtain ⟨σ, hσ⟩ := hbal₀.exists_smul_eq hbal
    rw [eqVolWeights_eq_of_smul_eq hσ, hα₀]

/-- The normalised equal-volume weights are maximal exactly at the pure powers (Proposition 2.7
of the paper). -/
theorem forall_eqVolWeights_le_iff {α : Site ι k} :
    (∀ β : Site ι k, eqVolWeights ν β ≤ eqVolWeights ν α) ↔ α.IsPurePower := by
  obtain ⟨α₀, hα₀⟩ := Finite.exists_max (eqVolWeights (k := k) ν)
  have hpure₀ : α₀.IsPurePower := by
    by_contra h
    obtain ⟨β, hβ⟩ := exists_lt_eqVolWeights_of_not_isPurePower (ν := ν) h
    linarith [hα₀ β]
  constructor
  · intro hmax
    by_contra h
    obtain ⟨β, hβ⟩ := exists_lt_eqVolWeights_of_not_isPurePower (ν := ν) h
    linarith [hmax β]
  · intro hpure β
    obtain ⟨σ, hσ⟩ := hpure₀.exists_smul_eq hpure
    rw [eqVolWeights_eq_of_smul_eq hσ]
    exact hα₀ β

end Posture
