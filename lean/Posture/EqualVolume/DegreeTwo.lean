import Posture.EqualVolume.Balancing
import Posture.Simplex.UniformMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Choose.Cast

/-!
# The equal-volume weights at degree two

At `k = 2` the sites are the pure powers `2 e_i` and the mixed sites `e_i + e_j`. The mixed
sites are the most balanced ones, so their weight is zero. The cell of `2 e_i` is a copy of
`F_i` scaled by `q = 1 - (n - 1) f_{2e_i} / 2`, so equal volume forces `q^d = 2/(n + 1)` with
`d = n - 2`. Hence `f_{2e_i} = 2/(n - 1) · (1 - (2/(n + 1))^{1/(n - 2)})`. For the quartic K3
surface (`n = 4`) this is `2/3 - 2√10/15 ≈ 0.245`. This is Example 2.8 of the paper. The K3 value
is the golden value pinned by the numerical test suite of `posture`.

## Main statements

* `Posture.eqVolWeights_two_eq_zero`: the mixed sites have weight zero.
* `Posture.lagCell_eqVolWeights_two`: the cell of a pure power.
* `Posture.eqVolWeights_uniformMeasure_two`: the weight of the pure powers.
* `Posture.eqVolWeights_uniformMeasure_two_of_card_eq_four`: the K3 value.
-/

open MeasureTheory Set

namespace Posture

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At degree two, a site with entries at most one is most balanced. -/
theorem Site.isMostBalanced_of_le_one {α : Site ι 2} (hα : ∀ i, α i ≤ 1) : α.IsMostBalanced := by
  obtain ⟨l, hl⟩ := α.exists_eq_zero
  exact ⟨l, hl, fun i j _ _ ↦ by have := hα i; omega⟩

/-- A site of degree two has an entry `2` or all entries at most `1`. -/
theorem Site.exists_eq_two_or_le_one (β : Site ι 2) : (∃ l, β l = 2) ∨ ∀ m, β m ≤ 1 := by
  by_contra h
  simp only [not_or, not_exists, not_forall, not_le] at h
  obtain ⟨h2, m, hm⟩ := h
  have := β.apply_le m
  exact h2 m (by omega)

/-- A site of degree two with entries at most `1` has an entry `1` away from any given index. -/
theorem Site.exists_ne_eq_one_of_le_one {β : Site ι 2} (h : ∀ m, β m ≤ 1) (i : ι) :
    ∃ l, l ≠ i ∧ β l = 1 := by
  by_contra hcon
  simp only [not_exists, not_and] at hcon
  have := Site.apply_eq_of_forall_ne_eq_zero (α := β) (i := i) fun l hl ↦ by
    have := h l; have := hcon l hl; omega
  have := h i
  omega

/-- The site `e_i + e_j`, `i ≠ j`, has entries at most `1`. -/
theorem Site.le_one_of_coe_eq_single_add_single {k : ℕ} {β : Site ι k} {i j : ι} (hij : i ≠ j)
    (hβ : ⇑β = Pi.single i 1 + Pi.single j 1) (m : ι) : β m ≤ 1 := by
  rw [hβ]
  simp only [Pi.add_apply, Pi.single_apply]
  split_ifs <;> simp_all

/-- The cost of the site `e_i + e_j` is `2 (y_i + y_j)`. -/
theorem cost_eq_of_coe_eq_single_add_single {k : ℕ} {β : Site ι k} {i j : ι}
    (hβ : ⇑β = Pi.single i 1 + Pi.single j 1) (y : SimplexBoundary ι) :
    cost β y = 2 * (y i + y j) := by
  rw [cost_apply, hβ]
  simp [Pi.single_apply, add_mul, Finset.sum_add_distrib]

/-- At degree two there are `N = n (n + 1) / 2` sites. -/
theorem card_site_two [Fact (3 ≤ Fintype.card ι)] :
    (Fintype.card (Site ι 2) : ℝ) = Fintype.card ι * (Fintype.card ι + 1) / 2 := by
  have hn : 3 ≤ Fintype.card ι := Fact.out
  rw [Site.card_eq, card_sites, Nat.choose_eq_zero_of_lt (by omega : 2 - 1 < Fintype.card ι - 1),
    Nat.sub_zero, show 2 + Fintype.card ι - 1 = Fintype.card ι + 1 by omega,
    Nat.choose_symm_of_eq_add (show Fintype.card ι + 1 = Fintype.card ι - 1 + 2 by omega),
    Nat.cast_choose_two]
  push_cast
  ring

/-- Solving the equal-volume equation at degree two: `q^(n-2)/n = 2/(n(n+1))` with
`q = 1 - (n - 1) x/2 ∈ [0, 1]` gives `x = 2/(n - 1) · (1 - (2/(n + 1))^{1/(n - 2)})`. -/
theorem eq_of_scaled_volume_eq {n : ℕ} (hn : 3 ≤ n) {x : ℝ}
    (hx1 : ((n : ℝ) - 1) * (x / 2) ≤ 1)
    (hvol : (1 - ((n : ℝ) - 1) * (x / 2)) ^ (n - 2) / n = 1 / ((n : ℝ) * (n + 1) / 2)) :
    x = 2 / ((n : ℝ) - 1) * (1 - (2 / ((n : ℝ) + 1)) ^ (1 / ((n : ℝ) - 2))) := by
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hn1 : (n : ℝ) - 1 ≠ 0 := by linarith
  set q := 1 - ((n : ℝ) - 1) * (x / 2) with hq
  have hq0 : 0 ≤ q := by linarith
  have hpow : q ^ (n - 2) = 2 / ((n : ℝ) + 1) := by
    rw [div_eq_iff (by positivity)] at hvol
    rw [hvol]
    field_simp
  have hroot : (2 / ((n : ℝ) + 1)) ^ (1 / ((n : ℝ) - 2)) = q := by
    rw [← hpow, one_div, show (n : ℝ) - 2 = ((n - 2 : ℕ) : ℝ) by
      rw [Nat.cast_sub (by omega : 2 ≤ n)]; norm_num, Real.pow_rpow_inv_natCast hq0 (by omega)]
  rw [hroot, hq]
  field_simp
  ring

/-- `(2/5)^(1/2) = √10/5`. -/
theorem two_fifths_rpow_half : (2 / 5 : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt 10 / 5 := by
  rw [← Real.sqrt_eq_rpow, Real.sqrt_eq_iff_mul_self_eq (by norm_num) (by positivity)]
  nlinarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 10 by norm_num)]

variable [Fact (3 ≤ Fintype.card ι)] {ν : Measure (SimplexBoundary ι)} [IsFiniteMeasure ν]
  [ν.IsOpenPosMeasure] [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν]
  [FacetHyperplaneNull ν]

/-- At degree two the mixed sites `e_i + e_j` have weight zero, for any measure with the
properties of Section 2 (Example 2.8 of the paper). -/
theorem eqVolWeights_two_eq_zero {α : Site ι 2} (hα : ∀ i, α i ≤ 1) : eqVolWeights ν α = 0 :=
  eqVolWeights_eq_zero_iff.2 (Site.isMostBalanced_of_le_one hα)

omit [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν] [FacetHyperplaneNull ν] in
/-- `e_i + e_j` is an allowed site of degree two (`n ≥ 3` leaves a zero entry). -/
theorem exists_site_two_eq_single_add_single (i j : ι) :
    ∃ β : Site ι 2, ⇑β = Pi.single i 1 + Pi.single j 1 := by
  obtain ⟨l, hli, hlj⟩ := exists_ne_ne Fact.out i j
  exact ⟨Site.mk (Pi.single i 1 + Pi.single j 1)
    (mem_sites.2 ⟨by simp [Finset.sum_add_distrib], l, by simp [hli, hlj]⟩), rfl⟩

/-- (Example 2.8.) A point of the cell of the pure power `2 e_i` lies on `F_i`, and each other
coordinate is at least `f_{2e_i}/2`: compare with the costs `2 (y_i + y_j)` of the sites
`e_i + e_j`, which have weight zero. -/
theorem lagCell_eqVolWeights_two_subset {α : Site ι 2} {i : ι} (hα : α i = 2)
    {y : SimplexBoundary ι} (hy : y ∈ lagCell (eqVolWeights ν) α) :
    y ∈ SimplexBoundary.facet i ∧ ∀ j, j ≠ i → eqVolWeights ν α / 2 ≤ y j := by
  obtain ⟨l, hl, hmax⟩ := (isSymmetric_eqVolWeights (ν := ν)).exists_mem_facet_forall_le hy
  obtain rfl : i = l := by_contra fun h ↦ by
    have := hmax i
    rw [hα, Site.apply_eq_zero_of_apply_eq hα (Ne.symm h)] at this
    omega
  refine ⟨hl, fun j hj ↦ ?_⟩
  obtain ⟨β, hβ⟩ := exists_site_two_eq_single_add_single i j
  have h := mem_lagCell.1 hy β
  rw [wcost_apply, wcost_apply, cost_eq_of_apply_eq hα, cost_eq_of_coe_eq_single_add_single hβ,
    eqVolWeights_two_eq_zero (Site.le_one_of_coe_eq_single_add_single hj.symm hβ),
    SimplexBoundary.mem_facet.1 hl] at h
  linarith

/-- (Example 2.8.) Conversely, a point of `F_i` whose other coordinates are at least
`f_{2e_i}/2` lies in the cell of `2 e_i`: the other pure powers have the same weight, and every
other site `β` has weight zero and an entry `β_l = 1` with `l ≠ i`. -/
theorem mem_lagCell_eqVolWeights_two {α : Site ι 2} {i : ι} (hα : α i = 2)
    {y : SimplexBoundary ι} (hyi : y ∈ SimplexBoundary.facet i)
    (hy : ∀ j, j ≠ i → eqVolWeights ν α / 2 ≤ y j) : y ∈ lagCell (eqVolWeights ν) α :=
  mem_lagCell.2 fun β ↦ by
    rw [wcost_apply, wcost_apply, cost_eq_of_apply_eq hα, SimplexBoundary.mem_facet.1 hyi,
      mul_zero, zero_add]
    rcases β.exists_eq_two_or_le_one with ⟨l, hl⟩ | hβ1
    · obtain ⟨σ, hσ⟩ :=
        (Site.isPurePower_of_apply_eq hα).exists_smul_eq (Site.isPurePower_of_apply_eq hl)
      rw [eqVolWeights_eq_of_smul_eq hσ]
      linarith [cost_nonneg β y]
    obtain ⟨l, hli, hl⟩ := β.exists_ne_eq_one_of_le_one hβ1 i
    rw [eqVolWeights_two_eq_zero hβ1, add_zero]
    linarith [two_mul_le_cost hl.ge y, hy l hli]

/-- At degree two the cell of the pure power `2 e_i` is the part of the facet `F_i` where every
other coordinate is at least `f_{2e_i}/2`: a copy of `F_i` scaled by
`q = 1 - (n - 1) f_{2e_i}/2` (Example 2.8 of the paper). -/
theorem lagCell_eqVolWeights_two {α : Site ι 2} {i : ι} (hα : α i = 2) :
    lagCell (eqVolWeights ν) α =
      {y | y ∈ SimplexBoundary.facet i ∧ ∀ j, j ≠ i → eqVolWeights ν α / 2 ≤ y j} :=
  Set.ext fun _ ↦ ⟨lagCell_eqVolWeights_two_subset hα,
    fun ⟨hyi, hy⟩ ↦ mem_lagCell_eqVolWeights_two hα hyi hy⟩

/-- At degree two, the scaled facet that forms the cell of a pure power is nonempty, so its scale
`1 - (n - 1) f/2` is nonnegative. -/
theorem eqVolWeights_two_le {α : Site ι 2} {i : ι} (hα : α i = 2) :
    ((Fintype.card ι : ℝ) - 1) * (eqVolWeights ν α / 2) ≤ 1 := by
  have hpos := (isEqualVolume_eqVolWeights (ν := ν) (k := 2)).measureReal_lagCell_pos α
  obtain ⟨y, hy⟩ : (lagCell (eqVolWeights ν) α).Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measureReal_empty] at hpos
    exact lt_irrefl _ hpos
  rw [lagCell_eqVolWeights_two hα] at hy
  have hsum := y.sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), SimplexBoundary.mem_facet.1 hy.1, zero_add]
    at hsum
  have := Finset.card_nsmul_le_sum (Finset.univ.erase i) (fun j ↦ y j) (eqVolWeights ν α / 2)
    fun j hj ↦ hy.2 j (Finset.ne_of_mem_erase hj)
  rwa [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
    Nat.cast_sub Fintype.card_pos, Nat.cast_one, hsum] at this

end Posture

namespace Posture

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- At degree two the pure powers `2 e_i` have weight
`2/(n - 1) · (1 - (2/(n + 1))^{1/(n - 2)})` for the uniform measure (Example 2.8 of the
paper, equation (2.17)). -/
theorem eqVolWeights_uniformMeasure_two [Fact (3 ≤ Fintype.card ι)] {α : Site ι 2} {i : ι}
    (hα : α i = 2) :
    eqVolWeights (uniformMeasure ι) α =
      2 / ((Fintype.card ι : ℝ) - 1) *
        (1 - (2 / ((Fintype.card ι : ℝ) + 1)) ^ (1 / ((Fintype.card ι : ℝ) - 2))) := by
  have hvol := isEqualVolume_eqVolWeights (ν := uniformMeasure ι) (k := 2) α
  rw [lagCell_eqVolWeights_two hα, uniformMeasure_real_scaledFacet i
    (div_nonneg (eqVolWeights_nonneg α) zero_le_two) (eqVolWeights_two_le hα), probReal_univ,
    card_site_two] at hvol
  exact eq_of_scaled_volume_eq Fact.out (eqVolWeights_two_le hα) hvol

/-- For the quartic K3 surface (`n = 4`) the pure powers at degree two have weight
`2/3 - 2√10/15` (Example 2.8 of the paper). -/
theorem eqVolWeights_uniformMeasure_two_of_card_eq_four (hι : Fintype.card ι = 4)
    {α : Site ι 2} {i : ι} (hα : α i = 2) :
    eqVolWeights (uniformMeasure ι) α = 2 / 3 - 2 * Real.sqrt 10 / 15 := by
  have : Fact (3 ≤ Fintype.card ι) := ⟨by omega⟩
  rw [eqVolWeights_uniformMeasure_two hα, hι]
  norm_num [two_fifths_rpow_half]
  ring

end Posture
