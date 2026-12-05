import Posture.Simplex.Costs
import Posture.Simplex.FacetMeasure

/-!
# The facet rule

For symmetric weights `v`, exchanging two coordinates of a site gives a competitor with the same
weight. This alone controls where the cells can lie. A point `y` of `𝕃^v_α` is ordered
oppositely to `α`. It lies on a facet `F_i` on which `α_i` is maximal. And distinct cells meet
in null sets. This is Lemma 2.1 of the paper.

## Main statements

* `Posture.Site.IsSymmetric.mul_sub_nonpos`: Lemma 2.1(i).
* `Posture.Site.IsSymmetric.exists_mem_facet_forall_le`,
  `Posture.Site.IsSymmetric.forall_le_of_mem_facetInterior`,
  `Posture.Site.IsSymmetric.pos_of_mem_facetInterior`: Lemma 2.1(ii).
* `Posture.Site.IsSymmetric.nullTies`: Lemma 2.1(iii).
-/

open MeasureTheory Set

namespace Posture

open SimplexBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} {v : Site ι k → ℝ} {α : Site ι k}
  {y : SimplexBoundary ι}

namespace Site.IsSymmetric

/-- **Facet rule (i)** (Lemma 2.1(i) of the paper). For symmetric weights, a point of the cell
of `α` is ordered oppositely to `α`: `(α_i - α_j)(y_i - y_j) ≤ 0`. -/
theorem mul_sub_nonpos (hv : Site.IsSymmetric v) (hy : y ∈ lagCell v α) (i j : ι) :
    ((α i : ℝ) - α j) * (y i - y j) ≤ 0 := by
  have h := mem_lagCell.1 hy (Equiv.swap i j • α)
  rw [wcost_apply, wcost_apply, hv] at h
  nlinarith [cost_swap_sub_cost α i j y]

/-- **Facet rule (ii)** (Lemma 2.1(ii) of the paper). For symmetric weights, every point of the
cell of `α` lies on a facet `F_i` with `α_i = max_j α_j`. -/
theorem exists_mem_facet_forall_le (hv : Site.IsSymmetric v) (hy : y ∈ lagCell v α) :
    ∃ i, y ∈ facet i ∧ ∀ j, α j ≤ α i := by
  obtain ⟨j, hj⟩ := y.exists_eq_zero
  have : Nonempty ι := ⟨j⟩
  obtain ⟨i, hi⟩ := α.exists_forall_le
  by_cases hyi : y i = 0
  · exact ⟨i, hyi, hi⟩
  refine ⟨j, hj, fun l ↦ (hi l).trans ?_⟩
  have h := hv.mul_sub_nonpos hy i j
  rw [hj, sub_zero] at h
  have : (α i : ℝ) ≤ α j :=
    sub_nonpos.1 (nonpos_of_mul_nonpos_left h ((y.nonneg i).lt_of_ne (Ne.symm hyi)))
  exact_mod_cast this

/-- Lemma 2.1(ii): if a point of the cell of `α` lies in the relative interior of `F_i`, then
`α_i` is maximal. -/
theorem forall_le_of_mem_facetInterior (hv : Site.IsSymmetric v) (hy : y ∈ lagCell v α)
    {i : ι} (hi : y ∈ facetInterior i) : ∀ j, α j ≤ α i := by
  obtain ⟨j, hj, hmax⟩ := hv.exists_mem_facet_forall_le hy
  obtain rfl : j = i := by_contra fun hji ↦ notMem_facet_of_mem_facetInterior hji hi hj
  exact hmax

/-- Lemma 2.1(ii): if a point of the cell of `α` lies in the relative interior of `F_i`, then
`α_i > 0`. -/
theorem pos_of_mem_facetInterior [NeZero k] (hv : Site.IsSymmetric v) (hy : y ∈ lagCell v α)
    {i : ι} (hi : y ∈ facetInterior i) : 0 < α i := by
  obtain ⟨j, hj⟩ := α.exists_pos
  exact hj.trans_le (hv.forall_le_of_mem_facetInterior hy hi j)

/-- **Facet rule (iii)** (Lemma 2.1(iii) of the paper). For symmetric weights, distinct cells
meet in null sets. Otherwise their costs agree on a facet `F_i` (`FacetHyperplaneNull`), so one
of the two sites omits `i`; but both own points of the relative
interior of `F_i`, where the facet rule (ii) forces `α_i > 0`. -/
theorem nullTies [Fact (3 ≤ Fintype.card ι)] {ν : Measure (SimplexBoundary ι)}
    [FacetHyperplaneNull ν] (hv : Site.IsSymmetric v) : Laguerre.NullTies ν cost v := by
  intro α β hαβ
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · exact absurd (Subsingleton.elim α β) hαβ
  have : NeZero k := ⟨hk.ne'⟩
  by_contra hne
  obtain ⟨i, hi⟩ := exists_measure_inter_facetInterior_ne_zero hne
  obtain ⟨p, ⟨hpα, hpβ⟩, hp⟩ := nonempty_of_measure_ne_zero hi
  rcases eq_or_apply_eq_zero_of_wcost_eq_on_facet
      (forall_wcost_eq_on_facet_of_measure_ne_zero hi) with h | h | h
  · exact hαβ h
  · exact (hv.pos_of_mem_facetInterior hpα hp).ne' h
  · exact (hv.pos_of_mem_facetInterior hpβ hp).ne' h

end Site.IsSymmetric

end Posture
