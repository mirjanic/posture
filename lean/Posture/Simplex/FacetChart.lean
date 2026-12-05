import Posture.Simplex.Boundary
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Affine charts of the facets

The facet `F_i` lies in the hyperplane section `A_i = {y | y_i = 0, ∑ y = 1}` of `ℝ^ι`, of
dimension `d = n - 2`. For `j ≠ i`, forgetting the coordinates `i` and `j` identifies `A_i` with
`ℝ^K`, where `K = ι \ {i, j}`; the inverse chart recovers `y_i = 0` and `y_j = 1 - ∑_K y`. For
the sup norms the projection is `1`-Lipschitz and the chart is `n`-Lipschitz. So the
`d`-dimensional Hausdorff measure of a subset of `A_i` lies between the Lebesgue measure of its
projection and `n^d` times it, because on `ℝ^K` the `|K|`-dimensional Hausdorff measure is the
Lebesgue measure (`hausdorffMeasure_pi_real`).

This comparison is all that the uniform measure on `B` needs: facets have finite measure,
relatively open pieces of facets have positive measure, and hyperplane sections of facets are
null.

## Main definitions

* `Posture.FacetChart.Idx i j`: the coordinates `K = ι \ {i, j}`.
* `Posture.FacetChart.hyperplane i`: the hyperplane section `A_i`.
* `Posture.FacetChart.proj i j`: forgetting the coordinates `i` and `j`.
* `Posture.FacetChart.chart i j`: the affine chart `ℝ^K → A_i`.

## Main statements

* `Posture.FacetChart.volume_proj_image_le`,
  `Posture.FacetChart.hausdorffMeasure_le_volume_proj_image`: the comparison of measures on
  `A_i`.
* `Posture.FacetChart.volume_le_hausdorffMeasure_chart_image`: the chart does not shrink
  measure.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Posture.FacetChart

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}

variable (i j) in
/-- The coordinates `K = ι \ {i, j}` of the chart of `A_i`. -/
abbrev Idx : Finset ι :=
  (Finset.univ.erase i).erase j

variable (i) in
/-- The hyperplane section `A_i = {y | y_i = 0, ∑ y = 1}`, the affine span of the facet `F_i`. -/
def hyperplane : Set (ι → ℝ) :=
  {y | y i = 0 ∧ ∑ l, y l = 1}

variable (i j) in
/-- Forgetting the coordinates `i` and `j`. -/
def proj : (ι → ℝ) →ₗ[ℝ] (Idx i j → ℝ) :=
  LinearMap.pi fun l ↦ LinearMap.proj (l : ι)

variable (i j) in
/-- The linear part of the chart: `z` on `K`, `-∑ z` at `j` and `0` at `i`. -/
def chartLinear : (Idx i j → ℝ) →ₗ[ℝ] (ι → ℝ) :=
  LinearMap.pi fun l ↦
    if h : l ∈ Idx i j then LinearMap.proj ⟨l, h⟩ else if l = j then -∑ m, LinearMap.proj m else 0

variable (i j) in
/-- The affine chart `ℝ^K → A_i`: `z ↦ y` with `y = z` on `K`, `y_j = 1 - ∑ z` and `y_i = 0`. -/
def chart : (Idx i j → ℝ) →ᵃ[ℝ] (ι → ℝ) :=
  (chartLinear i j).toAffineMap + AffineMap.const ℝ (Idx i j → ℝ) (Pi.single j 1 : ι → ℝ)

/-- Membership in `K`. -/
theorem mem_idx {l : ι} : l ∈ Idx i j ↔ l ≠ j ∧ l ≠ i := by
  simp

/-- `K` has `n - 2` elements. -/
theorem card_idx (hij : i ≠ j) : Fintype.card (Idx i j) = Fintype.card ι - 2 := by
  rw [Fintype.card_coe, Finset.card_erase_of_mem (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩),
    Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ]
  omega

omit [DecidableEq ι] in
/-- Two distinct indices make `n ≥ 2`. -/
theorem two_le_card (hij : i ≠ j) : 2 ≤ Fintype.card ι := by
  classical
  have := Finset.card_le_univ ({i, j} : Finset ι)
  rwa [Finset.card_pair hij] at this

/-- `K` has `n - 2` elements, as a real number. -/
theorem card_idx_real (hij : i ≠ j) :
    (Fintype.card (Idx i j) : ℝ) = (Fintype.card ι : ℝ) - 2 := by
  rw [card_idx hij, Nat.cast_sub (two_le_card hij)]
  norm_num

/-- The projection in coordinates. -/
@[simp]
theorem proj_apply (y : ι → ℝ) (l : Idx i j) : proj i j y l = y l :=
  rfl

/-- The chart in coordinates. -/
theorem chart_apply (z : Idx i j → ℝ) (l : ι) :
    chart i j z l = (if h : l ∈ Idx i j then z ⟨l, h⟩ else if l = j then -∑ m, z m else 0) +
      (Pi.single j 1 : ι → ℝ) l := by
  simp only [chart, chartLinear, AffineMap.coe_add, LinearMap.coe_toAffineMap,
    AffineMap.coe_const, Pi.add_apply, LinearMap.pi_apply, Function.const_apply]
  split_ifs <;> simp [LinearMap.sum_apply]

/-- The chart on `K`. -/
theorem chart_apply_of_mem (z : Idx i j → ℝ) {l : ι} (hl : l ∈ Idx i j) :
    chart i j z l = z ⟨l, hl⟩ := by
  rw [chart_apply, dite_eq_left hl, Pi.single_eq_of_ne (mem_idx.1 hl).1, add_zero]

/-- The chart on `K`, for a coordinate of `K`. -/
@[simp]
theorem chart_apply_coe (z : Idx i j → ℝ) (m : Idx i j) : chart i j z m = z m :=
  chart_apply_of_mem z m.2

/-- The chart at `j`. -/
theorem chart_apply_right (z : Idx i j → ℝ) : chart i j z j = 1 - ∑ m, z m := by
  have : j ∉ Idx i j := by simp
  rw [chart_apply, dite_eq_right this, ite_eq_left rfl, Pi.single_eq_same]
  ring

/-- The chart at `i`. -/
theorem chart_apply_left (hij : i ≠ j) (z : Idx i j → ℝ) : chart i j z i = 0 := by
  have : i ∉ Idx i j := by simp
  rw [chart_apply, dite_eq_right this, ite_eq_right hij, Pi.single_eq_of_ne hij, add_zero]

/-- The chart takes values in `A_i`. -/
theorem chart_mem_hyperplane (hij : i ≠ j) (z : Idx i j → ℝ) : chart i j z ∈ hyperplane i := by
  refine ⟨chart_apply_left hij z, ?_⟩
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
    (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), chart_apply_left hij,
    chart_apply_right, ← Finset.sum_coe_sort (Idx i j) (chart i j z),
    Finset.sum_congr rfl fun m _ ↦ chart_apply_coe z m]
  ring

/-- The projection inverts the chart. -/
@[simp]
theorem proj_chart (z : Idx i j → ℝ) : proj i j (chart i j z) = z := by
  funext l
  rw [proj_apply, chart_apply_coe]

/-- The chart inverts the projection on `A_i`. -/
theorem chart_proj (hij : i ≠ j) {y : ι → ℝ} (hy : y ∈ hyperplane i) :
    chart i j (proj i j y) = y := by
  funext l
  by_cases hl : l ∈ Idx i j
  · rw [chart_apply_of_mem _ hl, proj_apply]
  by_cases hlj : l = j
  · have hs := hy.2
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
      (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩), hy.1,
      ← Finset.sum_coe_sort (Idx i j) y] at hs
    rw [hlj, chart_apply_right]
    simp only [proj_apply]
    linarith
  · have hli : l = i := by simpa [hlj] using hl
    rw [hli, chart_apply_left hij, hy.1]

/-- The projection is `1`-Lipschitz for the sup norms. -/
theorem lipschitzWith_proj : LipschitzWith 1 (proj i j) :=
  LipschitzWith.of_dist_le_mul fun y y' ↦ by
    rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
    exact fun l ↦ dist_le_pi_dist y y' l

/-- The chart is `n`-Lipschitz for the sup norms: the coordinate `j` is minus a sum of `n - 2`
coordinates. -/
theorem lipschitzWith_chart (hij : i ≠ j) : LipschitzWith (Fintype.card ι) (chart i j) :=
  LipschitzWith.of_dist_le_mul fun z z' ↦ by
    have hK : (Fintype.card (Idx i j) : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast Fintype.card_subtype_le _
    have h1 : (1 : ℝ) ≤ Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
    rw [NNReal.coe_natCast, dist_pi_le_iff (by positivity)]
    intro l
    by_cases hl : l ∈ Idx i j
    · rw [chart_apply_of_mem _ hl, chart_apply_of_mem _ hl]
      exact (dist_le_pi_dist z z' ⟨l, hl⟩).trans (le_mul_of_one_le_left dist_nonneg h1)
    by_cases hlj : l = j
    · rw [hlj, chart_apply_right, chart_apply_right, Real.dist_eq]
      have h2 : ∑ m, |z' m - z m| ≤ ∑ _m : Idx i j, dist z z' :=
        Finset.sum_le_sum fun m _ ↦ by rw [← Real.dist_eq, dist_comm]; exact dist_le_pi_dist z z' m
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
      calc |1 - ∑ m, z m - (1 - ∑ m, z' m)| = |∑ m, (z' m - z m)| := by
            rw [Finset.sum_sub_distrib]; ring_nf
        _ ≤ ∑ m, |z' m - z m| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ _ := h2.trans (mul_le_mul_of_nonneg_right hK dist_nonneg)
    · have hli : l = i := by simpa [hlj] using hl
      rw [hli, chart_apply_left hij, chart_apply_left hij, dist_self]
      positivity

/-- The Lebesgue measure of the projection of a set is at most its `|K|`-dimensional Hausdorff
measure. -/
theorem volume_proj_image_le (s : Set (ι → ℝ)) :
    volume (proj i j '' s) ≤ μH[(Fintype.card (Idx i j) : ℝ)] s := by
  rw [← hausdorffMeasure_pi_real]
  simpa using lipschitzWith_proj.hausdorffMeasure_image_le
    (d := (Fintype.card (Idx i j) : ℝ)) (Nat.cast_nonneg _) s

/-- The chart does not shrink measure: the `|K|`-dimensional Hausdorff measure of the image of a
set is at least its Lebesgue measure. -/
theorem volume_le_hausdorffMeasure_chart_image (E : Set (Idx i j → ℝ)) :
    volume E ≤ μH[(Fintype.card (Idx i j) : ℝ)] (chart i j '' E) := by
  have := volume_proj_image_le (i := i) (j := j) (chart i j '' E)
  rwa [Set.image_image, Set.image_congr fun z _ ↦ proj_chart z, Set.image_id'] at this

/-- On `A_i`, the `|K|`-dimensional Hausdorff measure is at most `n^|K|` times the Lebesgue measure
of the projection. -/
theorem hausdorffMeasure_le_volume_proj_image (hij : i ≠ j) {s : Set (ι → ℝ)}
    (hs : s ⊆ hyperplane i) :
    μH[(Fintype.card (Idx i j) : ℝ)] s ≤
      (Fintype.card ι : ℝ≥0∞) ^ (Fintype.card (Idx i j) : ℝ) * volume (proj i j '' s) := by
  have hs' : chart i j '' (proj i j '' s) = s := by
    rw [Set.image_image, Set.image_congr fun y hy ↦ chart_proj hij (hs hy), Set.image_id']
  rw [← hausdorffMeasure_pi_real]
  calc μH[(Fintype.card (Idx i j) : ℝ)] s =
        μH[(Fintype.card (Idx i j) : ℝ)] (chart i j '' (proj i j '' s)) := by rw [hs']
    _ ≤ _ := by
      simpa using (lipschitzWith_chart hij).hausdorffMeasure_image_le (Nat.cast_nonneg _) _

/-- The chart maps the ball of radius `r/n` around the projection of a point `y` of `A_i` into the
ball of radius `r` around `y`. -/
theorem dist_chart_lt (hij : i ≠ j) {y : ι → ℝ} (hy : y ∈ hyperplane i) {r : ℝ}
    {z : Idx i j → ℝ} (hz : dist z (proj i j y) < r / Fintype.card ι) :
    dist (chart i j z) y < r := by
  have hn : (0 : ℝ) < Fintype.card ι := by exact_mod_cast Fintype.card_pos_iff.2 ⟨i⟩
  calc dist (chart i j z) y = dist (chart i j z) (chart i j (proj i j y)) := by
        rw [chart_proj hij hy]
    _ ≤ Fintype.card ι * dist z (proj i j y) := by
        simpa using (lipschitzWith_chart hij).dist_le_mul z (proj i j y)
    _ < Fintype.card ι * (r / Fintype.card ι) := by gcongr
    _ = r := by field_simp

end Posture.FacetChart
