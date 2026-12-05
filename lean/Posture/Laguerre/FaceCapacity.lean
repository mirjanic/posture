import Posture.Laguerre.NormalForm

/-!
# Face capacity from original monomial normal forms

Fixed owners cover a source face by at most one cell for each fixed label.
Their total target bounds its measure. This yields a necessary condition
for null overlaps and a certificate that an original monomial problem fails.

The monomial construction, fixed-label count and geometric source measure
remain inputs; this file does not formalize the elliptic CICY equations.
-/

open MeasureTheory Set

namespace Posture.Laguerre

variable {X A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] [MeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ} {v : A → ℝ}
  {S : Set X} {N : A → A}

/-- If every owner on a source face is fixed, the face measure is bounded
by the sum of the closed volumes of the fixed labels. -/
theorem measure_face_le_sum_fixed_cellVolumes
    (howner : ∀ a x, x ∈ S → x ∈ cell c v a → N a = a) :
    μ.real S ≤ ∑ a : {a : A // N a = a}, cellVolumes μ c v a := by
  classical
  have hsub : S ⊆ ⋃ a : {a : A // N a = a}, cell c v a := by
    intro x hx
    obtain ⟨a, ha⟩ := exists_eq_envelope (c := c) (v := v) x
    have hcell : x ∈ cell c v a := mem_cell_iff_eq_envelope.2 ha
    exact mem_iUnion.mpr ⟨⟨a, howner a x hx hcell⟩, hcell⟩
  exact (measureReal_mono hsub).trans
    (measureReal_iUnion_fintype_le (fun a : {a : A // N a = a} ↦ cell c v a))

section Compact

variable [TopologicalSpace X] [CompactSpace X] [OpensMeasurableSpace X]
  {m : A → ℝ} {h : A → ℝ}

/-- At a positive-target optimizer with null overlaps, the fixed labels'
targets must supply the entire exposed source face. -/
theorem measure_face_le_sum_fixed_targets_of_nullTies_of_isMaxOn
    (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a)
    (hsum : ∑ a, m a = μ.real univ) (hv : IsMaxOn (dual μ c m) univ v)
    (hnull : NullTies μ c v)
    (hcost : ∀ a x, c a x - c (N a) x ≤ h a)
    (hflat : ∀ a x, x ∈ S → c a x - c (N a) x = h a) :
    μ.real S ≤ ∑ a : {a : A // N a = a}, m a := by
  have hstrict := strictNormalForm_of_nullTies_of_isMaxOn
    (N := fun _ : Unit ↦ N) (h := fun _ ↦ h) hc hm hv hnull (fun _ ↦ hcost)
  have hbound := measure_face_le_sum_fixed_cellVolumes (μ := μ) (N := N)
    (fun a x hx ha ↦ normalForm_eq_of_mem_cell
      (S := fun _ : Unit ↦ S) (N := fun _ ↦ N) (h := fun _ ↦ h)
      (fun _ ↦ hflat) hstrict (i := ()) hx ha)
  simpa only [cellVolumes_eq_of_isMaxOn hc hsum hv hnull] using hbound

/-- If the exposed face exceeds its fixed labels' total target, every
positive-target optimizer has a positive-volume overlap. -/
theorem not_nullTies_of_normalForm_capacity
    (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a)
    (hsum : ∑ a, m a = μ.real univ) (hv : IsMaxOn (dual μ c m) univ v)
    (hcost : ∀ a x, c a x - c (N a) x ≤ h a)
    (hflat : ∀ a x, x ∈ S → c a x - c (N a) x = h a)
    (hcapacity : (∑ a : {a : A // N a = a}, m a) < μ.real S) :
    ¬ NullTies μ c v := by
  intro hnull
  exact not_lt_of_ge (measure_face_le_sum_fixed_targets_of_nullTies_of_isMaxOn
    hc hm hsum hv hnull hcost hflat) hcapacity

end Compact

end Posture.Laguerre
