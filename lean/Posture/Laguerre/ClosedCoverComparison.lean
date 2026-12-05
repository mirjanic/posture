import Posture.Laguerre.Comparison

/-!
# Comparison through a closed cover

An alternative proof of the comparison principle uses only cell inequalities and a closed
cover. It does not use the difference of the two lower envelopes or a second-largest weight
difference. The assumptions are exactly those of `exists_eq_add_const_of_le_cellVolumes`.
-/

open MeasureTheory Set

namespace Posture.Laguerre

variable {X A : Type*}

/-- A strict gap between weight differences prevents the corresponding cells for the two
weight vectors from meeting. No continuity or measure hypotheses are needed. -/
theorem disjoint_cell_of_sub_lt {c : A → X → ℝ} {f v : A → ℝ} {a b : A}
    (h : v b - f b < v a - f a) : Disjoint (cell c v a) (cell c f b) := by
  rw [Set.disjoint_left]
  intro x hxv hxf
  linarith [hxv b, hxf a]

section Topology

variable [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X} [μ.IsOpenPosMeasure]

/-- Under full support, a closed set whose complement is null is the entire space. -/
theorem eq_univ_of_isClosed_of_measure_compl_eq_zero {s : Set X} (hs : IsClosed s)
    (hμ : μ sᶜ = 0) : s = univ := by
  apply eq_univ_of_forall
  intro x
  by_contra hx
  exact hs.isOpen_compl.measure_ne_zero μ ⟨x, hx⟩ hμ

end Topology

variable [Finite A] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ}
  [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- **Comparison principle by a closed cover.** Positive prescribed cell volumes for `f`
and the corresponding lower bounds for `v` force the weights to differ by a constant.
The proof does not analyse the difference of lower envelopes. -/
theorem exists_eq_add_const_of_le_cellVolumes_closedCover (hc : ∀ a, Continuous (c a))
    {m f v : A → ℝ} (hm : ∀ a, 0 < m a) (hf : ∀ a, cellVolumes μ c f a = m a)
    (hv : ∀ a, m a ≤ cellVolumes μ c v a) : ∃ t : ℝ, v = fun a ↦ f a + t := by
  classical
  cases isEmpty_or_nonempty A
  · exact ⟨0, funext isEmptyElim⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a ↦ v a - f a
  by_contra hne
  obtain ⟨b, hb⟩ := exists_sub_lt_of_ne ha₀ hne
  let S : Set A := {a | v a - f a = v a₀ - f a₀}
  let U : Set X := ⋃ a ∈ S, cell c v a
  let W : Set X := ⋃ a ∈ Sᶜ, cell c f a
  have hU : IsClosed U := S.toFinite.isClosed_biUnion fun a _ ↦ isClosed_cell hc a
  have hW : IsClosed W := Sᶜ.toFinite.isClosed_biUnion fun a _ ↦ isClosed_cell hc a
  have hdisj : Disjoint U W := by
    rw [Set.disjoint_left]
    intro x hxU hxW
    obtain ⟨a, ha, hxa⟩ := mem_iUnion.1 hxU |>.imp fun _ h ↦ mem_iUnion.1 h
    obtain ⟨d, hd, hxd⟩ := mem_iUnion.1 hxW |>.imp fun _ h ↦ mem_iUnion.1 h
    have hda : v d - f d < v a - f a := by
      have hane : v d - f d ≠ v a₀ - f a₀ := hd
      have hae : v a - f a = v a₀ - f a₀ := ha
      rw [hae]
      exact (ha₀ d).lt_of_ne hane
    exact Set.disjoint_left.1 (disjoint_cell_of_sub_lt hda) hxa hxd
  have hnull : μ (U ∪ W)ᶜ = 0 := by
    apply measure_mono_null (t := ⋃ a ∈ S, cell c f a \ cell c v a)
    · intro x hx
      obtain ⟨a, hxa⟩ := mem_iUnion.1
        ((iUnion_cell (c := c) (v := f)).symm ▸ mem_univ x)
      have ha : a ∈ S := by
        by_contra hna
        exact hx (Or.inr (mem_biUnion hna hxa))
      exact mem_biUnion ha ⟨hxa, fun hxv ↦ hx (Or.inl (mem_biUnion ha hxv))⟩
    · apply (measure_biUnion_null_iff (to_countable S)).2
      intro a ha
      exact measure_cell_diff_cell_eq_zero hc
        (fun d ↦ (ha.symm ▸ ha₀ d : _)) ((hf a).trans_le (hv a))
  have hcover : U ∪ W = univ :=
    eq_univ_of_isClosed_of_measure_compl_eq_zero (hU.union hW) hnull
  obtain ⟨xU, hxU⟩ := nonempty_cell_of_pos ((hm a₀).trans_le (hv a₀))
  have hxU' : xU ∈ U := mem_biUnion (show a₀ ∈ S from rfl) hxU
  obtain ⟨xW, hxW⟩ := nonempty_cell_of_pos ((hm b).trans_eq (hf b).symm)
  have hxW' : xW ∈ W := mem_biUnion (show b ∈ Sᶜ from ne_of_lt hb) hxW
  obtain ⟨x, hx⟩ := isPreconnected_closed_iff.1 isPreconnected_univ U W hU hW
    (by rw [hcover]) ⟨xU, mem_univ _, hxU'⟩ ⟨xW, mem_univ _, hxW'⟩
  exact Set.disjoint_left.1 hdisj hx.2.1 hx.2.2

end Posture.Laguerre
