import Posture.Laguerre.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.Order.IntermediateValue

/-!
# The comparison principle for Laguerre cells

Let `f` be weights whose closed cells have prescribed positive volumes `m a`, and let `v` be
weights whose closed cells have volumes *at least* `m a`. Then `v - f` is constant. The
hypotheses are only that the costs are continuous, the space is connected, and the measure is
finite with full support. In particular, the volumes of `f` determine `f` up to a constant.

This is Proposition 2.3 of the paper, stated there for equal target masses `1/N` on the simplex
boundary. The remark after its proof notes that the argument works for arbitrary positive
target masses, which is the form proved here. Theorem 4.3 of the paper turns the limiting cell
volume bounds into equality using exactly this statement.

The proof: let `M` be the maximum of `v - f`, attained on the set `S` of sites. The cells of `S`
for `v` sit inside their cells for `f` and are not smaller, so they agree up to null sets.
There `L^v - L^f = M`, while `L^v - L^f ≤ M' < M` on the other cells of `f`. So `L^v - L^f`
avoids `(M', M)` almost everywhere, hence everywhere by full support. That contradicts the
intermediate value theorem on the connected space unless `S` is everything.

## Main statements

* `Posture.Laguerre.exists_eq_add_const_of_le_cellVolumes`: the comparison principle.
* `Posture.Laguerre.exists_eq_add_const_of_cellVolumes_eq`: weights with the same
  prescribed cell volumes differ by a constant.

## References

* P. Berglund, T. Hübsch, V. Jejjala, V. Mirjanić, C. Mishra, *Balanced metric potentials at
  the large complex structure limit*, Proposition 2.3.
-/

open MeasureTheory Set

namespace Posture.Laguerre

section Topology

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X] {μ : Measure X}

/-- With full support, a continuous function that avoids an open interval almost everywhere
avoids it everywhere. -/
theorem preimage_Ioo_eq_empty_of_measure_eq_zero [μ.IsOpenPosMeasure] {g : X → ℝ}
    (hg : Continuous g) {a b : ℝ} (h : μ (g ⁻¹' Ioo a b) = 0) : g ⁻¹' Ioo a b = ∅ :=
  not_nonempty_iff_eq_empty.1 fun hne ↦ (isOpen_Ioo.preimage hg).measure_ne_zero μ hne h

omit [MeasurableSpace X] in
/-- On a connected space, a continuous function with a value `≥ b` and a value `≤ a`, where
`a < b`, takes a value in `(a, b)`. -/
theorem exists_mem_Ioo_of_preconnected [PreconnectedSpace X] {g : X → ℝ} (hg : Continuous g)
    {x₁ x₂ : X} {a b : ℝ} (hab : a < b) (h₁ : b ≤ g x₁) (h₂ : g x₂ ≤ a) :
    ∃ x, g x ∈ Ioo a b := by
  obtain ⟨x, hx⟩ := intermediate_value_univ x₂ x₁ hg
    (show (a + b) / 2 ∈ Icc (g x₂) (g x₁) from ⟨by linarith, by linarith⟩)
  exact ⟨x, by rw [hx]; constructor <;> linarith⟩

end Topology

variable {X A : Type*} [Finite A] [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ}

omit [Finite A] [TopologicalSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] in
/-- A cell of positive volume is nonempty. -/
theorem nonempty_cell_of_pos {v : A → ℝ} {a : A} (h : 0 < cellVolumes μ c v a) :
    (cell c v a).Nonempty :=
  nonempty_of_measure_ne_zero (μ := μ) fun h0 ↦ by simp [cellVolumes, Measure.real, h0] at h

omit [Finite A] in
/-- If `a` maximises `v - f` and its cell for `v` is at least as large as its cell for `f`, the
two cells agree up to a null set. -/
theorem measure_cell_diff_cell_eq_zero (hc : ∀ a, Continuous (c a)) {f v : A → ℝ} {a : A}
    (h : ∀ b, v b - f b ≤ v a - f a) (hvol : cellVolumes μ c f a ≤ cellVolumes μ c v a) :
    μ (cell c f a \ cell c v a) = 0 := by
  rw [measure_sdiff (cell_subset_cell_of_forall_sub_le h)
    (measurableSet_cell hc a).nullMeasurableSet (measure_ne_top μ _), tsub_eq_zero_iff_le]
  exact (ENNReal.toReal_le_toReal (measure_ne_top μ _) (measure_ne_top μ _)).1 hvol

omit [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Let `M` be the maximum of `v - f`, and `M'` an upper bound for its values below `M`. Then
`L^v - L^f` takes values in `(M', M)` only at points of a cell of `f`, for a maximising site,
that are missing from the cell of `v`. -/
theorem preimage_Ioo_subset [Nonempty A] {f v : A → ℝ} {M M' : ℝ}
    (hM : ∀ b, v b - f b ≤ M) (hM' : ∀ b, v b - f b < M → v b - f b ≤ M') :
    (fun x ↦ envelope c v x - envelope c f x) ⁻¹' Ioo M' M ⊆
      ⋃ a ∈ {a | v a - f a = M}, cell c f a \ cell c v a := by
  intro x ⟨hx₁, hx₂⟩
  obtain ⟨a, ha⟩ := mem_iUnion.1 ((iUnion_cell (c := c) (v := f)).symm ▸ mem_univ x)
  have hle := envelope_sub_envelope_le_of_mem_cell (v := v) ha
  have haM : v a - f a = M := by
    by_contra hne
    linarith [hM' a ((hM a).lt_of_ne hne)]
  refine mem_biUnion haM ⟨ha, fun hxv ↦ ?_⟩
  have := envelope_sub_envelope_eq_of_mem_cell (fun b ↦ haM ▸ hM b) hxv
  linarith

/-- If some value of `g` lies below the maximum `g a₀`, there is a largest such value `g b₀`. -/
theorem exists_lt_forall_le_of_lt {g : A → ℝ} {a₀ b : A} (hb : g b < g a₀) :
    ∃ b₀, g b₀ < g a₀ ∧ ∀ c, g c < g a₀ → g c ≤ g b₀ := by
  classical
  have := Fintype.ofFinite A
  obtain ⟨b₀, hb₀, hmax⟩ := Finset.exists_max_image (Finset.univ.filter fun c ↦ g c < g a₀) g
    ⟨b, by simpa using hb⟩
  exact ⟨b₀, (Finset.mem_filter.1 hb₀).2, fun c hc ↦ hmax c (by simpa using hc)⟩

omit [Finite A] in
/-- Unless `v - f` is constant, some value of `v - f` lies below its maximum. -/
theorem exists_sub_lt_of_ne {f v : A → ℝ} {a₀ : A} (ha₀ : ∀ b, v b - f b ≤ v a₀ - f a₀)
    (hne : ¬∃ t : ℝ, v = fun a ↦ f a + t) : ∃ b, v b - f b < v a₀ - f a₀ := by
  by_contra h
  simp only [not_exists, not_lt] at h
  exact hne ⟨v a₀ - f a₀, funext fun b ↦ by linarith [ha₀ b, h b]⟩

/-- With the volume bounds of the comparison principle, `L^v - L^f` avoids the gap `(M', M)`
between the maximum `M` of `v - f` and the next value `M'`, up to a null set. -/
theorem measure_preimage_Ioo_eq_zero [Nonempty A] (hc : ∀ a, Continuous (c a)) {m f v : A → ℝ}
    (hf : ∀ a, cellVolumes μ c f a = m a) (hv : ∀ a, m a ≤ cellVolumes μ c v a) {a₀ b₀ : A}
    (ha₀ : ∀ b, v b - f b ≤ v a₀ - f a₀)
    (hb₀ : ∀ b, v b - f b < v a₀ - f a₀ → v b - f b ≤ v b₀ - f b₀) :
    μ ((fun x ↦ envelope c v x - envelope c f x) ⁻¹' Ioo (v b₀ - f b₀) (v a₀ - f a₀)) = 0 :=
  measure_mono_null (preimage_Ioo_subset ha₀ hb₀)
    ((measure_biUnion_null_iff (to_countable _)).2 fun a ha ↦
      measure_cell_diff_cell_eq_zero hc (fun b ↦ (ha.symm ▸ ha₀ b : _)) ((hf a).trans_le (hv a)))

variable [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- **Comparison principle** (Proposition 2.3 of the paper, for arbitrary positive target masses).
Suppose the closed cells of `f` have volumes `m a > 0`, and the closed cells of `v` have
volumes at least `m a`. Then `v` and `f` differ by a constant. -/
theorem exists_eq_add_const_of_le_cellVolumes (hc : ∀ a, Continuous (c a)) {m f v : A → ℝ}
    (hm : ∀ a, 0 < m a) (hf : ∀ a, cellVolumes μ c f a = m a)
    (hv : ∀ a, m a ≤ cellVolumes μ c v a) : ∃ t : ℝ, v = fun a ↦ f a + t := by
  cases isEmpty_or_nonempty A
  · exact ⟨0, funext isEmptyElim⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a ↦ v a - f a
  by_contra hne
  obtain ⟨b, hb⟩ := exists_sub_lt_of_ne ha₀ hne
  obtain ⟨b₀, hb₀, hmax⟩ := exists_lt_forall_le_of_lt (g := fun a ↦ v a - f a) hb
  have hg : Continuous fun x ↦ envelope c v x - envelope c f x :=
    (continuous_envelope hc).sub (continuous_envelope hc)
  have hempty := preimage_Ioo_eq_empty_of_measure_eq_zero hg
    (measure_preimage_Ioo_eq_zero hc hf hv ha₀ hmax)
  obtain ⟨x₁, hx₁⟩ := nonempty_cell_of_pos ((hm a₀).trans_le (hv a₀))
  obtain ⟨x₂, hx₂⟩ := nonempty_cell_of_pos ((hm b₀).trans_eq (hf b₀).symm)
  obtain ⟨x, hx⟩ := exists_mem_Ioo_of_preconnected hg hb₀
    (envelope_sub_envelope_eq_of_mem_cell ha₀ hx₁).ge (envelope_sub_envelope_le_of_mem_cell hx₂)
  exact (Set.eq_empty_iff_forall_notMem.1 hempty) x hx

/-- Weights whose closed cells have the same prescribed positive volumes differ by a
constant. -/
theorem exists_eq_add_const_of_cellVolumes_eq (hc : ∀ a, Continuous (c a)) {m f g : A → ℝ}
    (hm : ∀ a, 0 < m a) (hf : ∀ a, cellVolumes μ c f a = m a)
    (hg : ∀ a, cellVolumes μ c g a = m a) : ∃ t : ℝ, g = fun a ↦ f a + t :=
  exists_eq_add_const_of_le_cellVolumes hc hm hf fun a ↦ (hg a).ge

end Posture.Laguerre
