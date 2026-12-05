import Posture.Laguerre.Comparison

/-!
# A local comparison principle for Laguerre cells

The comparison principle `Posture.Laguerre.exists_eq_add_const_of_le_cellVolumes` compares
two weight vectors on all sites at once. Barrier arguments need it on a set of sites `D` with
boundary data outside `D`: if the cells of `v` are at least as large as those of `f` at every site
of `D`, then the largest value of `v - f` is taken outside `D`. This is the discrete maximum
principle of the equal-volume equation, the stability step for an expansion
`f = F + k⁻² F_2 + o(k⁻²)`.

The proof is that of the global principle. If the maximum `M` of `v - f` exceeded every value
outside `D`, all maximising sites would lie in `D`; their cells for `v` sit inside their cells for
`f` and are not smaller, so they agree up to null sets, and `L^v - L^f` avoids the interval
between `M` and the next value almost everywhere, hence everywhere by full support. That
contradicts the intermediate value theorem on the connected space.

## Main statements

* `Posture.Laguerre.sub_le_of_le_cellVolumes_on`: the one-sided local principle.
* `Posture.Laguerre.abs_sub_le_of_cellVolumes_eq_on`: two weight vectors with equal cell
  volumes on `D` differ on `D` by at most their largest difference outside `D`.
-/

open MeasureTheory Set

namespace Posture.Laguerre

variable {X A : Type*} [Finite A] [TopologicalSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ}
  [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- **Local comparison principle.** Let every closed cell of `f` have positive volume, and let the
cells of `v` be at least as large as those of `f` at every site of `D`. If `v - f ≤ M₀` at every
site outside `D`, and some site lies outside `D`, then `v - f ≤ M₀` at every site. -/
theorem sub_le_of_le_cellVolumes_on (hc : ∀ a, Continuous (c a)) {f v : A → ℝ} {D : Set A}
    (hpos : ∀ a, 0 < cellVolumes μ c f a)
    (hvol : ∀ a ∈ D, cellVolumes μ c f a ≤ cellVolumes μ c v a) {M₀ : ℝ}
    (hout : ∀ b ∉ D, v b - f b ≤ M₀) (hne : ∃ b, b ∉ D) :
    ∀ a, v a - f a ≤ M₀ := by
  obtain ⟨b₁, hb₁⟩ := hne
  have : Nonempty A := ⟨b₁⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a ↦ v a - f a
  by_contra hcon
  obtain ⟨a, ha⟩ : ∃ a, M₀ < v a - f a := by
    by_contra h
    exact hcon fun a ↦ le_of_not_gt fun ha ↦ h ⟨a, ha⟩
  have hM : M₀ < v a₀ - f a₀ := lt_of_lt_of_le ha (ha₀ a)
  have hb₁lt : v b₁ - f b₁ < v a₀ - f a₀ := lt_of_le_of_lt (hout b₁ hb₁) hM
  obtain ⟨b₀, hb₀, hmax⟩ := exists_lt_forall_le_of_lt (g := fun a ↦ v a - f a) hb₁lt
  -- every maximising site lies in `D`
  have hD : ∀ a, v a - f a = v a₀ - f a₀ → a ∈ D := by
    intro a h
    by_contra haD
    have := hout a haD
    linarith
  have hnull : μ ((fun x ↦ envelope c v x - envelope c f x) ⁻¹'
      Ioo (v b₀ - f b₀) (v a₀ - f a₀)) = 0 :=
    measure_mono_null (preimage_Ioo_subset ha₀ hmax)
      ((measure_biUnion_null_iff (to_countable _)).2 fun a ha ↦
        measure_cell_diff_cell_eq_zero hc (fun b ↦ (ha.symm ▸ ha₀ b : _)) (hvol a (hD a ha)))
  have hg : Continuous fun x ↦ envelope c v x - envelope c f x :=
    (continuous_envelope hc).sub (continuous_envelope hc)
  have hempty := preimage_Ioo_eq_empty_of_measure_eq_zero hg hnull
  obtain ⟨x₁, hx₁⟩ := nonempty_cell_of_pos ((hpos a₀).trans_le (hvol a₀ (hD a₀ rfl)))
  obtain ⟨x₂, hx₂⟩ := nonempty_cell_of_pos (hpos b₀)
  obtain ⟨x, hx⟩ := exists_mem_Ioo_of_preconnected hg hb₀
    (envelope_sub_envelope_eq_of_mem_cell ha₀ hx₁).ge (envelope_sub_envelope_le_of_mem_cell hx₂)
  exact (Set.eq_empty_iff_forall_notMem.1 hempty) x hx

/-- **Two-sided local comparison.** If `f` and `v` have the same positive cell volumes at every
site of `D`, all cells of both are of positive volume, and `|v - f| ≤ M₀` outside `D` (where some
site lies), then `|v - f| ≤ M₀` at every site. -/
theorem abs_sub_le_of_cellVolumes_eq_on (hc : ∀ a, Continuous (c a)) {f v : A → ℝ} {D : Set A}
    (hposf : ∀ a, 0 < cellVolumes μ c f a) (hposv : ∀ a, 0 < cellVolumes μ c v a)
    (hvol : ∀ a ∈ D, cellVolumes μ c f a = cellVolumes μ c v a) {M₀ : ℝ}
    (hout : ∀ b ∉ D, |v b - f b| ≤ M₀) (hne : ∃ b, b ∉ D) :
    ∀ a, |v a - f a| ≤ M₀ := by
  intro a
  have h1 := sub_le_of_le_cellVolumes_on hc hposf (fun a ha ↦ (hvol a ha).le)
    (fun b hb ↦ (le_abs_self _).trans (hout b hb)) hne a
  have h2 := sub_le_of_le_cellVolumes_on hc hposv (fun a ha ↦ (hvol a ha).ge)
    (fun b hb ↦ by have := abs_le.1 (hout b hb); linarith) hne a
  rw [abs_le]
  constructor <;> linarith

end Posture.Laguerre
