import Posture.Simplex.FacetChart
import Posture.Simplex.FacetMeasure
import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.OpenPos

/-!
# The uniform measure on the simplex boundary

The paper gives each facet its integral affine measure and normalises the sum to a probability
measure `ν`. All facets are congruent, so `ν(F_i) = 1/n`, and distinct facets meet in null sets.

We define `ν` as the `d`-dimensional Hausdorff measure on `B`, `d = n - 2`, normalised to total
mass one. In the affine chart of a facet that forgets two coordinates
(`Posture.FacetChart`), this Hausdorff measure is squeezed between the Lebesgue measure and
`n^d` times it. So facets have finite positive measure, relatively open pieces of facets have
positive measure, and hyperplane sections of facets are null. Coordinate permutations are
isometries of `B`, so they preserve `ν`, and all facets get the same mass `1/n`. A homothety of
ratio `q` centred at the barycentre of `F_i` scales Hausdorff measure by `q^d`; this gives the
volume of the scaled facets in Example 2.8.

Hausdorff measure is translation invariant and scales correctly under homotheties. On a facet it
is therefore a constant multiple of the integral affine measure of the paper, and after
normalisation the two agree.

## Main definitions

* `Posture.uniformMeasure ι`: the measure `ν` on `B`.

## Main statements

* Instances: `ν` is a probability measure, has full support, is invariant under permutations,
  and does not charge hyperplane sections of facets.
* `Posture.uniformMeasure_facet`: `ν(F_i) = 1/n`.
* `Posture.uniformMeasure_real_scaledFacet`: the scaled facets of Example 2.8.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Posture

open SimplexBoundary

variable (ι : Type*) [Fintype ι]

/-- The uniform measure `ν` on `B`: the `(n - 2)`-dimensional Hausdorff measure, normalised to
total mass one. -/
noncomputable def uniformMeasure : Measure (SimplexBoundary ι) :=
  (μH[(Fintype.card ι : ℝ) - 2] (univ : Set (SimplexBoundary ι)))⁻¹ •
    μH[(Fintype.card ι : ℝ) - 2]

variable {ι}

/-! ### Hausdorff measure on the facets -/

section Hausdorff

/-- With `n ≥ 3` the dimension `d = n - 2` of the facets is positive. -/
theorem facetDim_pos [Fact (3 ≤ Fintype.card ι)] : 0 < (Fintype.card ι : ℝ) - 2 := by
  have : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fact.out : 3 ≤ Fintype.card ι)
  linarith

/-- The facet `F_i` of `B`, seen in `ℝ^ι`. -/
theorem image_coe_facet (i : ι) :
    (fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' facet i = facetSet i := by
  ext y
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.coe_mem.1, hy⟩
  · intro hy
    exact ⟨mk y ⟨hy.1, i, hy.2⟩, hy.2, rfl⟩

/-- `B` carries the subspace metric, so its Hausdorff measures are those of `ℝ^ι`. -/
theorem hausdorffMeasure_image_coe {d : ℝ} (hd : 0 ≤ d) (s : Set (SimplexBoundary ι)) :
    μH[d] ((fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' s) = μH[d] s :=
  isometry_coe.hausdorffMeasure_image (Or.inl hd) s

/-- The facet `F_i` lies in the hyperplane section `A_i` charted by `Posture.FacetChart`. -/
theorem facetSet_subset_hyperplane (i : ι) : facetSet i ⊆ FacetChart.hyperplane i :=
  fun _ hy ↦ ⟨hy.2, hy.1.2⟩

/-- The facets have finite `(n - 2)`-dimensional Hausdorff measure: in the chart they lie in the
unit ball. -/
theorem hausdorffMeasure_facetSet_lt_top [Nontrivial ι] (i : ι) :
    μH[(Fintype.card ι : ℝ) - 2] (facetSet i) < ∞ := by
  classical
  obtain ⟨j, hj⟩ := exists_ne i
  rw [← FacetChart.card_idx_real hj.symm]
  refine (FacetChart.hausdorffMeasure_le_volume_proj_image hj.symm
    (facetSet_subset_hyperplane i)).trans_lt (ENNReal.mul_lt_top
    (ENNReal.rpow_lt_top_of_nonneg (Nat.cast_nonneg _) (ENNReal.natCast_ne_top _))
    ((measure_mono fun z hz ↦ ?_).trans_lt (measure_closedBall_lt_top (x := 0) (r := 1))))
  obtain ⟨y, hy, rfl⟩ := hz
  rw [mem_closedBall_zero_iff, pi_norm_le_iff_of_nonneg zero_le_one]
  intro l
  have := simplex_subset_pi_Icc hy.1 (l : ι) (mem_univ _)
  rw [FacetChart.proj_apply, Real.norm_eq_abs, abs_le]
  exact ⟨by linarith [this.1], this.2⟩

/-- `B` has finite `(n - 2)`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_univ_lt_top [Fact (3 ≤ Fintype.card ι)] :
    μH[(Fintype.card ι : ℝ) - 2] (univ : Set (SimplexBoundary ι)) < ∞ := by
  rw [← iUnion_facet]
  refine (measure_iUnion_fintype_le _ _).trans_lt (ENNReal.sum_lt_top.2 fun i _ ↦ ?_)
  rw [← hausdorffMeasure_image_coe facetDim_pos.le, image_coe_facet]
  exact hausdorffMeasure_facetSet_lt_top i

/-- A hyperplane section of a facet is null, unless the hyperplane contains the facet: in the
chart it is a proper affine subspace. -/
theorem hausdorffMeasure_facetSet_inter_eq_zero [Nontrivial ι] {i : ι} {g : (ι → ℝ) →ᵃ[ℝ] ℝ}
    (hg : ∃ y ∈ facetSet i, g y ≠ 0) :
    μH[(Fintype.card ι : ℝ) - 2] (facetSet i ∩ {y | g y = 0}) = 0 := by
  classical
  obtain ⟨j, hj⟩ := exists_ne i
  have hij := hj.symm
  obtain ⟨y₀, hy₀, hg₀⟩ := hg
  let P := (AffineSubspace.mk' (0 : ℝ) ⊥).comap (g.comp (FacetChart.chart i j))
  have hmem (z : FacetChart.Idx i j → ℝ) : z ∈ P ↔ g (FacetChart.chart i j z) = 0 := by
    simp [P, AffineSubspace.mem_comap, AffineSubspace.mem_mk']
  have hP : P ≠ ⊤ := fun h ↦ hg₀ (by
    have := (hmem (FacetChart.proj i j y₀)).1 (h ▸ AffineSubspace.mem_top ℝ _ _)
    rwa [FacetChart.chart_proj hij (facetSet_subset_hyperplane i hy₀)] at this)
  have hsub : FacetChart.proj i j '' (facetSet i ∩ {y | g y = 0}) ⊆ P := by
    rintro _ ⟨y, ⟨hy, hgy⟩, rfl⟩
    exact (hmem _).2 (by rwa [FacetChart.chart_proj hij (facetSet_subset_hyperplane i hy)])
  rw [← FacetChart.card_idx_real hij]
  refine le_antisymm ((FacetChart.hausdorffMeasure_le_volume_proj_image hij
    (inter_subset_left.trans (facetSet_subset_hyperplane i))).trans (le_of_eq ?_)) zero_le
  rw [measure_mono_null hsub (Measure.addHaar_affineSubspace volume P hP), mul_zero]

end Hausdorff

/-! ### The barycentre of a facet and homotheties centred at it -/

section Barycenter

variable [DecidableEq ι]

/-- The barycentre of `F_i`: coordinates `1/(n - 1)` off `i` and `0` at `i`. -/
noncomputable def facetBarycenter (i : ι) : ι → ℝ :=
  fun l ↦ (1 - (Pi.single i 1 : ι → ℝ) l) / (Fintype.card ι - 1)

/-- The barycentre of `F_i` lies on `F_i`. -/
@[simp]
theorem facetBarycenter_apply_self (i : ι) : facetBarycenter i i = 0 := by
  simp [facetBarycenter]

/-- The coordinates of the barycentre of `F_i` off `i`. -/
theorem facetBarycenter_apply_of_ne {i l : ι} (hl : l ≠ i) :
    facetBarycenter i l = 1 / (Fintype.card ι - 1) := by
  simp [facetBarycenter, hl]

/-- The coordinates of the barycentre lie in `[0, 1]`. -/
theorem facetBarycenter_mem_Icc [Nontrivial ι] (i l : ι) : facetBarycenter i l ∈ Icc (0 : ℝ) 1 := by
  have hn : (2 : ℝ) ≤ Fintype.card ι := by
    have : 2 ≤ Fintype.card ι := Fintype.one_lt_card
    exact_mod_cast this
  by_cases hl : l = i
  · rw [hl, facetBarycenter_apply_self]
    exact ⟨le_rfl, zero_le_one⟩
  · rw [facetBarycenter_apply_of_ne hl]
    exact ⟨div_nonneg zero_le_one (by linarith), by rw [div_le_one (by linarith)]; linarith⟩

/-- The coordinates of the barycentre add up to `1`. -/
theorem sum_facetBarycenter [Nontrivial ι] (i : ι) : ∑ l, facetBarycenter i l = 1 := by
  have hn : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
  simp only [facetBarycenter, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, Finset.sum_pi_single', Finset.mem_univ, ↓reduceIte]
  exact div_self (by linarith)

/-- A homothety of ratio `r` centred at the barycentre of `F_i`, in coordinates. -/
theorem homothety_facetBarycenter_apply (i : ι) (r : ℝ) (x : ι → ℝ) (l : ι) :
    AffineMap.homothety (facetBarycenter i) r x l = r * x l + (1 - r) * facetBarycenter i l := by
  rw [AffineMap.homothety_apply]
  simp only [vsub_eq_sub, vadd_eq_add, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
  ring

/-- The homothety of ratio `q = 1 - (n - 1) s` centred at the barycentre of `F_i` multiplies the
coordinates off `i` by `q` and adds `s`. -/
theorem homothety_facetBarycenter_apply_of_ne [Nontrivial ι] {i l : ι} (hl : l ≠ i) (s : ℝ)
    (x : ι → ℝ) :
    AffineMap.homothety (facetBarycenter i) (1 - ((Fintype.card ι : ℝ) - 1) * s) x l =
      (1 - ((Fintype.card ι : ℝ) - 1) * s) * x l + s := by
  have hn : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
  have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  rw [homothety_facetBarycenter_apply, facetBarycenter_apply_of_ne hl]
  field_simp
  ring

/-- A homothety centred at the barycentre of `F_i` maps the hyperplane section `A_i` to itself. -/
theorem homothety_facetBarycenter_mem_hyperplane [Nontrivial ι] (i : ι) (r : ℝ)
    {x : ι → ℝ} (hx : x ∈ FacetChart.hyperplane i) :
    AffineMap.homothety (facetBarycenter i) r x ∈ FacetChart.hyperplane i := by
  refine ⟨by simp [homothety_facetBarycenter_apply, hx.1], ?_⟩
  simp only [homothety_facetBarycenter_apply, Finset.sum_add_distrib, ← Finset.mul_sum, hx.2,
    sum_facetBarycenter]
  ring

/-- For `s ≥ 0` and `q = 1 - (n - 1) s ≥ 0`, the homothety of ratio `q` centred at the barycentre
maps `F_i` into the part of `F_i` where every other coordinate is at least `s`. -/
theorem homothety_mem_image_coe_scaledFacet [Nontrivial ι] {i : ι} {s : ℝ} (hs0 : 0 ≤ s)
    (hq : 0 ≤ 1 - ((Fintype.card ι : ℝ) - 1) * s) {x : ι → ℝ} (hx : x ∈ facetSet i) :
    AffineMap.homothety (facetBarycenter i) (1 - ((Fintype.card ι : ℝ) - 1) * s) x ∈
      (fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' {y | y ∈ facet i ∧ ∀ j, j ≠ i → s ≤ y j} := by
  have hxH := homothety_facetBarycenter_mem_hyperplane i (1 - ((Fintype.card ι : ℝ) - 1) * s)
    (facetSet_subset_hyperplane i hx)
  have hge (l : ι) (hl : l ≠ i) :
      s ≤ AffineMap.homothety (facetBarycenter i) (1 - ((Fintype.card ι : ℝ) - 1) * s) x l := by
    rw [homothety_facetBarycenter_apply_of_ne hl]
    nlinarith [hx.1.1 l]
  refine ⟨mk _ ⟨⟨fun l ↦ ?_, hxH.2⟩, i, hxH.1⟩, ⟨hxH.1, hge⟩, rfl⟩
  by_cases hl : l = i
  · rw [hl, hxH.1]
  · exact hs0.trans (hge l hl)

/-- Conversely, for `q = 1 - (n - 1) s > 0`, a point of `F_i` whose other coordinates are at
least `s` is the image of a point of `F_i` under the homothety of ratio `q`: apply the
homothety of ratio `q⁻¹`. -/
theorem mem_image_homothety_of_mem_scaledFacet [Nontrivial ι] {i : ι} {s : ℝ}
    (hq : 0 < 1 - ((Fintype.card ι : ℝ) - 1) * s) {y : SimplexBoundary ι}
    (hy : y ∈ facet i ∧ ∀ j, j ≠ i → s ≤ y j) :
    (y : ι → ℝ) ∈ AffineMap.homothety (facetBarycenter i) (1 - ((Fintype.card ι : ℝ) - 1) * s) ''
      facetSet i := by
  have hn : (1 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.one_lt_card
  have hn1 : (Fintype.card ι : ℝ) - 1 ≠ 0 := by linarith
  have hxH := homothety_facetBarycenter_mem_hyperplane i (1 - ((Fintype.card ι : ℝ) - 1) * s)⁻¹
    (facetSet_subset_hyperplane i ⟨y.coe_mem.1, hy.1⟩)
  refine ⟨_, ⟨⟨fun l ↦ ?_, hxH.2⟩, hxH.1⟩, ?_⟩
  · by_cases hl : l = i
    · rw [hl, hxH.1]
    rw [homothety_facetBarycenter_apply, facetBarycenter_apply_of_ne hl]
    have : (1 - ((Fintype.card ι : ℝ) - 1) * s)⁻¹ * y l +
        (1 - (1 - ((Fintype.card ι : ℝ) - 1) * s)⁻¹) * (1 / ((Fintype.card ι : ℝ) - 1)) =
          (y l - s) / (1 - ((Fintype.card ι : ℝ) - 1) * s) := by
      field_simp
      ring
    rw [this]
    exact div_nonneg (by linarith [hy.2 l hl]) hq.le
  · rw [← AffineMap.homothety_mul_apply, mul_inv_cancel₀ hq.ne', AffineMap.homothety_one,
      AffineMap.id_apply]

/-- **Scaled facets.** For `s ≥ 0` and `q = 1 - (n - 1) s > 0`, the part of `F_i` where every
other coordinate is at least `s` is the image of `F_i` under the homothety of ratio `q` centred
at the barycentre of `F_i`. -/
theorem image_coe_scaledFacet [Nontrivial ι] (i : ι) {s : ℝ} (hs0 : 0 ≤ s)
    (hq : 0 < 1 - ((Fintype.card ι : ℝ) - 1) * s) :
    (fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' {y | y ∈ facet i ∧ ∀ j, j ≠ i → s ≤ y j} =
      AffineMap.homothety (facetBarycenter i) (1 - ((Fintype.card ι : ℝ) - 1) * s) ''
        facetSet i := by
  ext w
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact mem_image_homothety_of_mem_scaledFacet hq hy
  · rintro ⟨x, hx, rfl⟩
    exact homothety_mem_image_coe_scaledFacet hs0 hq.le hx

end Barycenter

/-! ### Open sets have positive measure -/

section Positivity

/-- Moving a point `y` of `F_i` towards the barycentre of `F_i` by `t ∈ [0, 1]` gives a point of
`F_i`, within distance `t` of `y`, whose coordinates other than `i` are at least `t/(n - 1)`. -/
theorem exists_mem_facetSet_forall_le [Nontrivial ι] (y : SimplexBoundary ι)
    {i : ι} (hi : y i = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    ∃ z ∈ facetSet i, (∀ l, l ≠ i → t / (Fintype.card ι - 1) ≤ z l) ∧ dist z (y : ι → ℝ) ≤ t := by
  classical
  have hH := homothety_facetBarycenter_mem_hyperplane i (1 - t)
    (facetSet_subset_hyperplane i ⟨y.coe_mem.1, hi⟩)
  have hz (l : ι) : AffineMap.homothety (facetBarycenter i) (1 - t) y l =
      (1 - t) * y l + t * facetBarycenter i l := by
    rw [homothety_facetBarycenter_apply]
    ring
  refine ⟨_, ⟨⟨fun l ↦ ?_, hH.2⟩, hH.1⟩, fun l hl ↦ ?_, (dist_pi_le_iff ht0).2 fun l ↦ ?_⟩
  · rw [hz]
    exact add_nonneg (mul_nonneg (by linarith) (y.nonneg l))
      (mul_nonneg ht0 (facetBarycenter_mem_Icc i l).1)
  · rw [hz, facetBarycenter_apply_of_ne hl, mul_one_div]
    nlinarith [y.nonneg l]
  · rw [hz, Real.dist_eq, show (1 - t) * y l + t * facetBarycenter i l - y l =
      t * (facetBarycenter i l - y l) by ring, abs_mul, abs_of_nonneg ht0]
    have := facetBarycenter_mem_Icc i l
    exact mul_le_of_le_one_right ht0 (abs_le.2 ⟨by linarith [y.le_one l, this.1],
      by linarith [y.nonneg l, this.2]⟩)

/-- The points of `A_i` within `δ` of a point of `F_i` whose other coordinates are at least `δ`
lie in `F_i`. -/
theorem mem_facetSet_of_dist_lt {i : ι} {z w : ι → ℝ} {δ : ℝ} (hzl : ∀ l, l ≠ i → δ ≤ z l)
    (hw : w ∈ FacetChart.hyperplane i) (hwz : dist w z < δ) : w ∈ facetSet i := by
  refine ⟨⟨fun l ↦ ?_, hw.2⟩, hw.1⟩
  by_cases hli : l = i
  · rw [hli, hw.1]
  have h2 := (dist_le_pi_dist w z l).trans_lt hwz
  rw [Real.dist_eq] at h2
  linarith [hzl l hli, neg_abs_le (w l - z l)]

/-- A set of `B` whose image contains the chart image of a ball has positive measure. -/
theorem hausdorffMeasure_pos_of_chart_image_subset [Fact (3 ≤ Fintype.card ι)] [DecidableEq ι]
    {i j : ι} (hij : i ≠ j) {z : FacetChart.Idx i j → ℝ} {ρ : ℝ} (hρ : 0 < ρ)
    {U : Set (SimplexBoundary ι)} (hsub : FacetChart.chart i j '' Metric.ball z ρ ⊆
      (fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' U) :
    0 < μH[(Fintype.card ι : ℝ) - 2] U := by
  rw [← hausdorffMeasure_image_coe facetDim_pos.le, ← FacetChart.card_idx_real hij]
  exact (Metric.measure_ball_pos volume z hρ).trans_le
    ((FacetChart.volume_le_hausdorffMeasure_chart_image _).trans (measure_mono hsub))

/-- Open subsets of `B` have positive `(n - 2)`-dimensional Hausdorff measure: near any point
there is a point of the relative interior of a facet, and a small ball of the facet's chart
maps into the open set. -/
theorem hausdorffMeasure_pos_of_isOpen [Fact (3 ≤ Fintype.card ι)] {U : Set (SimplexBoundary ι)}
    (hU : IsOpen U) (hne : U.Nonempty) : 0 < μH[(Fintype.card ι : ℝ) - 2] U := by
  classical
  obtain ⟨y, hyU⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU y hyU
  obtain ⟨i, hi⟩ := y.exists_eq_zero
  obtain ⟨j, hj⟩ := exists_ne i
  have hn : (3 : ℝ) ≤ Fintype.card ι := by exact_mod_cast (Fact.out : 3 ≤ Fintype.card ι)
  have ht0 : 0 < min 1 (r / 2) := lt_min one_pos (half_pos hr)
  obtain ⟨z, hz, hzl, hzy⟩ := exists_mem_facetSet_forall_le y hi ht0.le (min_le_left _ _)
  set ρ := min (r / 2) (min 1 (r / 2) / (Fintype.card ι - 1))
  have hρ : 0 < ρ := lt_min (half_pos hr) (div_pos ht0 (by linarith))
  refine hausdorffMeasure_pos_of_chart_image_subset hj.symm (z := FacetChart.proj i j z)
    (ρ := ρ / Fintype.card ι) (div_pos hρ (by linarith)) ?_
  rintro _ ⟨w, hw, rfl⟩
  have hwz := FacetChart.dist_chart_lt hj.symm (facetSet_subset_hyperplane i hz) hw
  have hmem := mem_facetSet_of_dist_lt hzl (FacetChart.chart_mem_hyperplane hj.symm w)
    (hwz.trans_le (min_le_right _ _))
  refine ⟨mk _ ⟨hmem.1, i, hmem.2⟩, hball ?_, rfl⟩
  rw [Metric.mem_ball, ← isometry_coe.dist_eq]
  calc dist (FacetChart.chart i j w) (y : ι → ℝ)
      ≤ dist (FacetChart.chart i j w) z + dist z (y : ι → ℝ) := dist_triangle _ _ _
    _ < ρ + min 1 (r / 2) := add_lt_add_of_lt_of_le hwz hzy
    _ ≤ r / 2 + r / 2 := add_le_add (min_le_left _ _) (min_le_right _ _)
    _ = r := by ring

/-- `B` has positive `(n - 2)`-dimensional Hausdorff measure. -/
theorem hausdorffMeasure_univ_pos [Fact (3 ≤ Fintype.card ι)] :
    0 < μH[(Fintype.card ι : ℝ) - 2] (univ : Set (SimplexBoundary ι)) :=
  hausdorffMeasure_pos_of_isOpen isOpen_univ univ_nonempty

end Positivity

/-! ### The measure class instances -/

/-- `ν` is a probability measure. -/
instance [Fact (3 ≤ Fintype.card ι)] : IsProbabilityMeasure (uniformMeasure ι) :=
  ⟨by
    rw [uniformMeasure, Measure.smul_apply, smul_eq_mul]
    exact ENNReal.inv_mul_cancel hausdorffMeasure_univ_pos.ne' hausdorffMeasure_univ_lt_top.ne⟩

/-- `ν` has full support on `B`. -/
instance [Fact (3 ≤ Fintype.card ι)] : (uniformMeasure ι).IsOpenPosMeasure :=
  ⟨fun _ hU hne ↦ by
    rw [uniformMeasure, Measure.smul_apply, smul_eq_mul]
    exact mul_ne_zero (ENNReal.inv_ne_zero.2 hausdorffMeasure_univ_lt_top.ne)
      (hausdorffMeasure_pos_of_isOpen hU hne).ne'⟩

/-- `ν` is invariant under coordinate permutations: they are isometries of `B`, so they preserve
Hausdorff measure (`hausdorffMeasure_smul`). -/
instance : SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) (uniformMeasure ι) :=
  ⟨fun σ s _ ↦ by
    simp only [uniformMeasure, Measure.smul_apply, Set.preimage_smul,
      hausdorffMeasure_smul σ⁻¹ (Or.inr (MulAction.surjective σ⁻¹))]⟩

/-- `ν` does not charge hyperplane sections of facets. -/
instance [Fact (3 ≤ Fintype.card ι)] : FacetHyperplaneNull (uniformMeasure ι) :=
  ⟨fun i g hg ↦ by
    have h0 := hausdorffMeasure_facetSet_inter_eq_zero (i := i) (g := g) (by
      obtain ⟨y, hy, hgy⟩ := hg
      exact ⟨y, by rw [← image_coe_facet]; exact ⟨y, hy, rfl⟩, hgy⟩)
    have : μH[(Fintype.card ι : ℝ) - 2] (facet i ∩ {y : SimplexBoundary ι | g y = 0}) = 0 := by
      rw [← hausdorffMeasure_image_coe facetDim_pos.le]
      exact measure_mono_null (by rintro _ ⟨y, ⟨hy, hgy⟩, rfl⟩; exact ⟨⟨y.coe_mem.1, hy⟩, hgy⟩) h0
    rw [uniformMeasure, Measure.smul_apply, smul_eq_mul, this, mul_zero]⟩

/-! ### Facets and scaled facets -/

/-- Each facet has volume `1/n`: the facets have equal volumes (`measureReal_facet_eq_facet`),
cover `B` and meet in null sets. -/
theorem uniformMeasure_facet [Fact (3 ≤ Fintype.card ι)] (i : ι) :
    uniformMeasure ι (facet i) = (Fintype.card ι : ℝ≥0∞)⁻¹ := by
  have h := measureReal_facet (ν := uniformMeasure ι) i
  rw [← ENNReal.ofReal_toReal (measure_ne_top (uniformMeasure ι) (facet i))]
  change ENNReal.ofReal ((uniformMeasure ι).real (facet i)) = _
  rw [h, probReal_univ, one_div, ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos),
    ENNReal.ofReal_natCast]

/-- For `q = 1 - (n - 1) s > 0` the scaled facet has `q^(n-2)` times the measure of `F_i`: a
homothety of ratio `q` scales `(n - 2)`-dimensional Hausdorff measure by `q^(n-2)`. -/
theorem uniformMeasure_scaledFacet_of_pos [Fact (3 ≤ Fintype.card ι)] (i : ι) {s : ℝ} (hs : 0 ≤ s)
    (hq : 0 < 1 - ((Fintype.card ι : ℝ) - 1) * s) :
    uniformMeasure ι {y | y ∈ facet i ∧ ∀ j, j ≠ i → s ≤ y j} =
      ((‖1 - ((Fintype.card ι : ℝ) - 1) * s‖₊ ^ ((Fintype.card ι : ℝ) - 2) : ℝ≥0) : ℝ≥0∞) *
        uniformMeasure ι (facet i) := by
  classical
  have hd := facetDim_pos (ι := ι)
  have hμ : μH[(Fintype.card ι : ℝ) - 2] {y : SimplexBoundary ι | y ∈ facet i ∧
      ∀ j, j ≠ i → s ≤ y j} = ‖1 - ((Fintype.card ι : ℝ) - 1) * s‖₊ ^
        ((Fintype.card ι : ℝ) - 2) • μH[(Fintype.card ι : ℝ) - 2] (facet i) := by
    rw [← hausdorffMeasure_image_coe hd.le, image_coe_scaledFacet i hs hq,
      hausdorffMeasure_homothety_image hd.le _ hq.ne', ← image_coe_facet,
      hausdorffMeasure_image_coe hd.le]
  simp only [uniformMeasure, Measure.smul_apply, smul_eq_mul, hμ, ENNReal.smul_def]
  ring

/-- If `(n - 1) s = 1`, a point of `F_i` whose other coordinates are at least `s` has all of them
equal to `s`: they add up to `1`. -/
theorem apply_eq_of_mem_scaledFacet {i : ι} {s : ℝ} (heq : ((Fintype.card ι : ℝ) - 1) * s = 1)
    {y : SimplexBoundary ι} (hy : y ∈ facet i ∧ ∀ j, j ≠ i → s ≤ y j) {l : ι} (hl : l ≠ i) :
    y l = s := by
  classical
  have hsum := y.sum_eq_one
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), mem_facet.1 hy.1, zero_add] at hsum
  have h0 : ∑ m ∈ Finset.univ.erase i, (y m - s) = 0 := by
    rw [Finset.sum_sub_distrib, hsum, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, nsmul_eq_mul,
      Nat.cast_sub (Fintype.card_pos_iff.2 ⟨i⟩), Nat.cast_one]
    linarith
  have := (Finset.sum_eq_zero_iff_of_nonneg fun m hm ↦ sub_nonneg.2
    (hy.2 m (Finset.ne_of_mem_erase hm))).1 h0 l (Finset.mem_erase.2 ⟨hl, Finset.mem_univ l⟩)
  linarith

/-- For `q = 1 - (n - 1) s = 0` the scaled facet is at most a point, so it is null. -/
theorem uniformMeasure_scaledFacet_of_eq [Fact (3 ≤ Fintype.card ι)] (i : ι) {s : ℝ}
    (heq : ((Fintype.card ι : ℝ) - 1) * s = 1) :
    uniformMeasure ι {y | y ∈ facet i ∧ ∀ j, j ≠ i → s ≤ y j} = 0 := by
  have hsub : {y : SimplexBoundary ι | y ∈ facet i ∧ ∀ j, j ≠ i → s ≤ y j}.Subsingleton := by
    intro y hy y' hy'
    ext l
    by_cases hl : l = i
    · rw [hl, mem_facet.1 hy.1, mem_facet.1 hy'.1]
    · rw [apply_eq_of_mem_scaledFacet heq hy hl, apply_eq_of_mem_scaledFacet heq hy' hl]
  have := Measure.nullSingletonClass_hausdorff (X := SimplexBoundary ι) (facetDim_pos (ι := ι))
  simp only [uniformMeasure, Measure.smul_apply,
    hsub.measure_zero μH[(Fintype.card ι : ℝ) - 2], smul_zero]

/-- **Scaled facets** (Example 2.8 of the paper). The part of `F_i` where every other coordinate
is at least `s` is a copy of `F_i` scaled by `q = 1 - (n - 1) s`, so it has volume
`q^(n-2)/n`. -/
theorem uniformMeasure_real_scaledFacet [Fact (3 ≤ Fintype.card ι)] (i : ι) {s : ℝ} (hs : 0 ≤ s)
    (hs' : ((Fintype.card ι : ℝ) - 1) * s ≤ 1) :
    (uniformMeasure ι).real {y | y ∈ facet i ∧ ∀ j, j ≠ i → s ≤ y j} =
      (1 - ((Fintype.card ι : ℝ) - 1) * s) ^ (Fintype.card ι - 2) / Fintype.card ι := by
  have h3 : 3 ≤ Fintype.card ι := Fact.out
  simp only [Measure.real]
  rcases hs'.lt_or_eq with hlt | heq
  · have hq : 0 < 1 - ((Fintype.card ι : ℝ) - 1) * s := by linarith
    have hdn : (Fintype.card ι : ℝ) - 2 = ((Fintype.card ι - 2 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
      norm_num
    rw [uniformMeasure_scaledFacet_of_pos i hs hq, uniformMeasure_facet, ENNReal.toReal_mul,
      ENNReal.coe_toReal, NNReal.coe_rpow, coe_nnnorm, Real.norm_of_nonneg hq.le, hdn,
      Real.rpow_natCast, ENNReal.toReal_inv, ENNReal.toReal_natCast, div_eq_mul_inv]
  · rw [uniformMeasure_scaledFacet_of_eq i heq, ENNReal.toReal_zero, heq, sub_self,
      zero_pow (by omega), zero_div]

end Posture
