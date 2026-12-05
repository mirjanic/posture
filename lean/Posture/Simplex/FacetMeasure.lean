import Posture.Simplex.Costs
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.MeasureTheory.Group.Defs
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Measure.Real

/-!
# Measures on the simplex boundary

The equal-volume theory of Section 2 of the paper uses the measure `ν` on `B` only through a
few properties. Each is a typeclass, and each theorem assumes only those its proof needs:

* `IsFiniteMeasure ν`;
* `ν.IsOpenPosMeasure`: `ν` has full support on `B`;
* `SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν`: `ν` is invariant under
  coordinate permutations;
* `Posture.FacetHyperplaneNull ν`: `ν` gives no mass to a hyperplane section of a facet
  unless the hyperplane contains the whole facet.

The concrete measure of the paper, `Posture.uniformMeasure`, has all four properties.

## Main definitions

* `Posture.FacetHyperplaneNull ν`: the last property above.

## Main statements

* `Posture.measure_facet_inter_facet`: distinct facets meet in a `ν`-null set.
* `Posture.measure_tie_eq_zero`: two weighted costs that differ somewhere on a facet tie on
  a null part of it.
* `Posture.measureReal_facet`: each facet carries volume `ν(B)/n`.
-/

open MeasureTheory Set

namespace Posture

open SimplexBoundary

variable {ι : Type*} [Fintype ι]

/-- A measure on `B` *does not charge hyperplane sections of facets*. If an affine function `g`
on `ℝ^ι` is not identically zero on the facet `F_i`, then `F_i ∩ {g = 0}` is `ν`-null. For a
measure that is absolutely continuous on each facet, this says that a proper affine subspace of
the facet's span is null. -/
class FacetHyperplaneNull (ν : Measure (SimplexBoundary ι)) : Prop where
  /-- An affine function that is not identically zero on `F_i` vanishes on a null part of
  `F_i`. -/
  measure_facet_inter_eq_zero : ∀ (i : ι) (g : (ι → ℝ) →ᵃ[ℝ] ℝ),
    (∃ y ∈ facet i, g y ≠ 0) → ν (facet i ∩ {y | g y = 0}) = 0

variable {ν : Measure (SimplexBoundary ι)}

/-- The facets are measurable. -/
theorem measurableSet_facet (i : ι) : MeasurableSet (facet i : Set (SimplexBoundary ι)) :=
  (isClosed_eq (continuous_apply_coe i) continuous_const).measurableSet

/-- Contrapositive form of `FacetHyperplaneNull`: an affine function vanishing on a part of
`F_i` of positive measure vanishes on all of `F_i`. -/
theorem FacetHyperplaneNull.forall_eq_zero_of_measure_ne_zero [FacetHyperplaneNull ν] {i : ι}
    {g : (ι → ℝ) →ᵃ[ℝ] ℝ} (h : ν (facet i ∩ {y | g y = 0}) ≠ 0) : ∀ y ∈ facet i, g y = 0 := by
  by_contra hne
  exact h (FacetHyperplaneNull.measure_facet_inter_eq_zero i g (by simpa using hne))

/-- Two weighted costs that differ somewhere on `F_i` tie only on a null part of `F_i`. -/
theorem measure_tie_eq_zero [FacetHyperplaneNull ν] [DecidableEq ι] {k : ℕ}
    {v : Site ι k → ℝ} {α β : Site ι k} {i : ι}
    (h : ∃ y ∈ facet i, wcost v α y ≠ wcost v β y) :
    ν (facet i ∩ {y | wcost v α y = wcost v β y}) = 0 := by
  have := FacetHyperplaneNull.measure_facet_inter_eq_zero (ν := ν) i
    (wcostAffine v α - wcostAffine v β) (by simpa [sub_eq_zero] using h)
  simpa [sub_eq_zero] using this

/-- Distinct facets meet in a null set. -/
theorem measure_facet_inter_facet [FacetHyperplaneNull ν] [Fact (3 ≤ Fintype.card ι)]
    {i j : ι} (hij : i ≠ j) : ν (facet i ∩ facet j) = 0 := by
  classical
  have := FacetHyperplaneNull.measure_facet_inter_eq_zero (ν := ν) i
    (LinearMap.proj j : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap ⟨vertex j, vertex_mem_facet hij.symm, by simp⟩
  simp only [LinearMap.coe_toAffineMap, LinearMap.proj_apply] at this
  exact this

/-- The relative boundary of a facet is null. -/
theorem measure_facet_diff_facetInterior [FacetHyperplaneNull ν] [Fact (3 ≤ Fintype.card ι)]
    (i : ι) : ν (facet i \ facetInterior i) = 0 := by
  rw [facet_diff_facetInterior]
  exact (measure_biUnion_null_iff (to_countable _)).2 fun j hj ↦ measure_facet_inter_facet
    (Ne.symm hj)

/-- Up to a null set, a facet is its relative interior. -/
theorem measure_inter_facet_eq [FacetHyperplaneNull ν] [Fact (3 ≤ Fintype.card ι)]
    (s : Set (SimplexBoundary ι)) (i : ι) : ν (s ∩ facet i) = ν (s ∩ facetInterior i) := by
  refine le_antisymm ?_ (measure_mono (inter_subset_inter_right _ (facetInterior_subset_facet i)))
  calc ν (s ∩ facet i) ≤ ν (s ∩ facetInterior i ∪ (facet i \ facetInterior i)) :=
        measure_mono fun y ⟨hs, hi⟩ ↦ by
          by_cases h : y ∈ facetInterior i
          exacts [Or.inl ⟨hs, h⟩, Or.inr ⟨hi, h⟩]
    _ ≤ ν (s ∩ facetInterior i) + ν (facet i \ facetInterior i) := measure_union_le _ _
    _ = ν (s ∩ facetInterior i) := by rw [measure_facet_diff_facetInterior, add_zero]

/-- A set of positive measure has a part of positive measure in the relative interior of some
facet. -/
theorem exists_measure_inter_facetInterior_ne_zero [FacetHyperplaneNull ν]
    [Fact (3 ≤ Fintype.card ι)] {s : Set (SimplexBoundary ι)} (hs : ν s ≠ 0) :
    ∃ i, ν (s ∩ facetInterior i) ≠ 0 := by
  by_contra h
  simp only [not_exists, not_not] at h
  refine hs ?_
  rw [show s = ⋃ i, s ∩ facet i by rw [← inter_iUnion, iUnion_facet, inter_univ],
    measure_iUnion_null_iff]
  exact fun i ↦ (measure_inter_facet_eq s i).trans (h i)

/-- If two cells meet in a set of positive measure inside `F_i`, their weighted costs agree on all
of `F_i`. -/
theorem forall_wcost_eq_on_facet_of_measure_ne_zero [FacetHyperplaneNull ν] [DecidableEq ι]
    {k : ℕ} {v : Site ι k → ℝ} {α β : Site ι k} {i : ι}
    (h : ν (lagCell v α ∩ lagCell v β ∩ facetInterior i) ≠ 0) :
    ∀ y ∈ facet i, wcost v α y = wcost v β y := by
  by_contra hne
  simp only [not_forall, exists_prop] at hne
  refine h (measure_mono_null ?_ (measure_tie_eq_zero hne))
  rintro y ⟨hy, hyi⟩
  exact ⟨hyi.1, wcost_eq_of_mem_lagCell_inter hy⟩

/-- If no two distinct weighted costs agree on a whole facet, distinct cells meet in null sets. -/
theorem nullTies_of_forall_exists_wcost_ne [FacetHyperplaneNull ν] [DecidableEq ι] {k : ℕ}
    {v : Site ι k → ℝ}
    (h : ∀ α β : Site ι k, α ≠ β → ∀ i, ∃ y ∈ facet i, wcost v α y ≠ wcost v β y) :
    Laguerre.NullTies ν cost v := by
  intro α β hαβ
  change ν (lagCell v α ∩ lagCell v β) = 0
  rw [show lagCell v α ∩ lagCell v β = ⋃ i, lagCell v α ∩ lagCell v β ∩ facet i by
    rw [← inter_iUnion, iUnion_facet, inter_univ]]
  refine measure_iUnion_null fun i ↦ measure_mono_null ?_ (measure_tie_eq_zero (h α β hαβ i))
  rintro y ⟨hy, hyi⟩
  exact ⟨hyi, wcost_eq_of_mem_lagCell_inter hy⟩

/-- The volume of a measurable set is the sum of the volumes of its parts on the facets. -/
theorem measureReal_eq_sum_inter_facet [IsFiniteMeasure ν] [FacetHyperplaneNull ν]
    [Fact (3 ≤ Fintype.card ι)] {s : Set (SimplexBoundary ι)} (hs : MeasurableSet s) :
    ν.real s = ∑ i, ν.real (s ∩ facet i) := by
  classical
  have := measure_biUnion_finset₀ (μ := ν) (s := Finset.univ) (f := fun i ↦ s ∩ facet i)
    (fun i _ j _ hij ↦ measure_mono_null (inter_subset_inter inter_subset_right
      inter_subset_right) (measure_facet_inter_facet hij))
    fun i _ ↦ (hs.inter (measurableSet_facet i)).nullMeasurableSet
  simp only [Finset.mem_univ, iUnion_true, ← inter_iUnion, iUnion_facet, inter_univ] at this
  simp only [Measure.real, this, ENNReal.toReal_sum fun i _ ↦ measure_ne_top ν _]

/-- All facets carry the same volume. -/
theorem measureReal_facet_eq_facet [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν]
    (i j : ι) : ν.real (facet i) = ν.real (facet j) := by
  classical
  have := SMulInvariantMeasure.measure_preimage_smul (μ := ν) (Equiv.swap i j)
    (measurableSet_facet j)
  rw [show facet j = facet (Equiv.swap i j i) by simp, preimage_smul_facet] at this
  simp only [Measure.real, this, Equiv.swap_apply_left]

/-- Each facet carries volume `ν(B)/n`. In particular `ν(F_i) = 1/n` for a probability
measure. -/
theorem measureReal_facet [IsFiniteMeasure ν]
    [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν] [FacetHyperplaneNull ν]
    [Fact (3 ≤ Fintype.card ι)] (i : ι) : ν.real (facet i) = ν.real univ / Fintype.card ι := by
  classical
  have hsum := measureReal_eq_sum_inter_facet (ν := ν) MeasurableSet.univ
  simp only [univ_inter, measureReal_facet_eq_facet (ν := ν) _ i, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hsum
  rw [hsum, mul_div_cancel_left₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- A measure with full support on `B` has positive total mass. -/
theorem measureReal_univ_pos [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [Nontrivial ι] :
    0 < ν.real univ :=
  ENNReal.toReal_pos (isOpen_univ.measure_ne_zero ν univ_nonempty) (measure_ne_top ν univ)

end Posture
