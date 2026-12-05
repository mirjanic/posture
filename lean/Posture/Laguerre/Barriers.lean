import Posture.Laguerre.SourceExpansion

/-!
# Comparing optimal weights with strict volume barriers

Closed-cell upper barriers and unique-owner lower barriers enclose every
normalized maximizer, including when the costs have positive-volume ties.
The comparison uses only the two one-sided volume bounds at a maximizer.
-/

open MeasureTheory Set

namespace Posture.Laguerre

variable {X A : Type*} {c : A → X → ℝ} {v l : A → ℝ}

/-- At a site maximizing the decrease of the weights, unique ownership can
only increase. This inclusion requires no measure or topology. -/
theorem uniqueCell_subset_uniqueCell_of_forall_sub_le {a : A}
    (h : ∀ b, l b - v b ≤ l a - v a) :
    uniqueCell c l a ⊆ uniqueCell c v a := by
  intro x hx b hba
  linarith [h b, hx b hba]

section Finite

variable [Finite A] [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {m u : A → ℝ} {j : A}

/-- Strict upper-barrier volumes away from the fixed anchor bound any weights
whose closed volumes are at least the targets. -/
theorem le_upperBarrier_of_closed_bounds
    (hv : ∀ a, m a ≤ cellVolumes μ c v a) (hj : v j = u j)
    (hu : ∀ a, a ≠ j → cellVolumes μ c u a < m a) : v ≤ u := by
  let : Nonempty A := ⟨j⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a ↦ v a - u a
  have hmono : cellVolumes μ c v a ≤ cellVolumes μ c u a :=
    measureReal_mono (cell_subset_cell_of_forall_sub_le ha)
  have haj : a = j := Classical.byContradiction fun hne ↦
    (not_lt_of_ge ((hv a).trans hmono)) (hu a hne)
  exact fun b ↦ sub_nonpos.mp (by simpa only [haj, hj, sub_self] using ha b)

/-- Every free coordinate is strictly below the upper barrier. -/
theorem lt_upperBarrier_of_closed_bounds
    (hv : ∀ a, m a ≤ cellVolumes μ c v a) (hj : v j = u j)
    (hu : ∀ a, a ≠ j → cellVolumes μ c u a < m a) {a : A} (ha : a ≠ j) :
    v a < u a := by
  have hle := le_upperBarrier_of_closed_bounds hv hj hu
  refine lt_of_le_of_ne (hle a) ?_
  intro heq
  have hmono : cellVolumes μ c v a ≤ cellVolumes μ c u a :=
    measureReal_mono (cell_subset_cell_of_forall_sub_le fun b ↦ by linarith [hle b])
  exact (not_lt_of_ge ((hv a).trans hmono)) (hu a ha)

/-- Strict lower unique-owner volumes away from the fixed anchor bound any
weights whose unique-owner volumes are at most the targets. -/
theorem lowerBarrier_le_of_unique_bounds
    (hv : ∀ a, μ.real (uniqueCell c v a) ≤ m a) (hj : l j = v j)
    (hl : ∀ a, a ≠ j → m a < μ.real (uniqueCell c l a)) : l ≤ v := by
  let : Nonempty A := ⟨j⟩
  obtain ⟨a, ha⟩ := Finite.exists_max fun a ↦ l a - v a
  have hmono : μ.real (uniqueCell c l a) ≤ μ.real (uniqueCell c v a) :=
    measureReal_mono (uniqueCell_subset_uniqueCell_of_forall_sub_le ha)
  have haj : a = j := Classical.byContradiction fun hne ↦
    (not_lt_of_ge (hmono.trans (hv a))) (hl a hne)
  exact fun b ↦ sub_nonpos.mp (by simpa only [haj, hj, sub_self] using ha b)

/-- Every free coordinate is strictly above the lower barrier. -/
theorem lowerBarrier_lt_of_unique_bounds
    (hv : ∀ a, μ.real (uniqueCell c v a) ≤ m a) (hj : l j = v j)
    (hl : ∀ a, a ≠ j → m a < μ.real (uniqueCell c l a)) {a : A} (ha : a ≠ j) :
    l a < v a := by
  have hle := lowerBarrier_le_of_unique_bounds hv hj hl
  refine lt_of_le_of_ne (hle a) ?_
  intro heq
  have hmono : μ.real (uniqueCell c l a) ≤ μ.real (uniqueCell c v a) :=
    measureReal_mono (uniqueCell_subset_uniqueCell_of_forall_sub_le fun b ↦ by linarith [hle b])
  exact (not_lt_of_ge (hmono.trans (hv a))) (hl a ha)

/-- Price separation between the two barriers excludes ownership at every
weight vector satisfying the optimal closed and unique volume bounds. -/
theorem disjoint_cell_of_volume_barriers
    (hclosed : ∀ a, m a ≤ cellVolumes μ c v a)
    (hunique : ∀ a, μ.real (uniqueCell c v a) ≤ m a)
    (hjl : l j = v j) (hju : v j = u j)
    (hl : ∀ a, a ≠ j → m a < μ.real (uniqueCell c l a))
    (hu : ∀ a, a ≠ j → cellVolumes μ c u a < m a)
    {S : Set X} {a b : A}
    (hprice : ∀ x ∈ S, c a x + u a < c b x + l b) :
    Disjoint S (cell c v b) := by
  have hlow := lowerBarrier_le_of_unique_bounds hunique hjl hl
  have hupp := le_upperBarrier_of_closed_bounds hclosed hju hu
  refine disjoint_left.2 ?_
  intro x hx hcell
  linarith [hprice x hx, hlow b, hupp a, hcell a]

end Finite

section Compact

variable [Fintype A] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {m u : A → ℝ} {j : A}

/-- Two strict volume barriers enclose every anchored dual maximizer. -/
theorem bounds_of_isMaxOn_of_volume_barriers (hc : ∀ a, Continuous (c a))
    (hv : IsMaxOn (dual μ c m) univ v) (hjl : l j = v j) (hju : v j = u j)
    (hl : ∀ a, a ≠ j → m a < μ.real (uniqueCell c l a))
    (hu : ∀ a, a ≠ j → cellVolumes μ c u a < m a) : l ≤ v ∧ v ≤ u := by
  exact ⟨lowerBarrier_le_of_unique_bounds (uniqueCell_volume_le_of_isMaxOn hc hv) hjl hl,
    le_upperBarrier_of_closed_bounds (le_cellVolumes_of_isMaxOn hc hv) hju hu⟩

/-- Every free coordinate of an anchored maximizer lies strictly between
the two volume barriers. -/
theorem strict_bounds_of_isMaxOn_of_volume_barriers (hc : ∀ a, Continuous (c a))
    (hv : IsMaxOn (dual μ c m) univ v) (hjl : l j = v j) (hju : v j = u j)
    (hl : ∀ a, a ≠ j → m a < μ.real (uniqueCell c l a))
    (hu : ∀ a, a ≠ j → cellVolumes μ c u a < m a) {a : A} (ha : a ≠ j) :
    l a < v a ∧ v a < u a := by
  exact ⟨lowerBarrier_lt_of_unique_bounds (uniqueCell_volume_le_of_isMaxOn hc hv) hjl hl ha,
    lt_upperBarrier_of_closed_bounds (le_cellVolumes_of_isMaxOn hc hv) hju hu ha⟩

/-- A uniform price inequality between the two barriers excludes a source
set from a recipient's cell at every anchored maximizer. -/
theorem disjoint_cell_of_isMaxOn_of_volume_barriers (hc : ∀ a, Continuous (c a))
    (hv : IsMaxOn (dual μ c m) univ v) (hjl : l j = v j) (hju : v j = u j)
    (hl : ∀ a, a ≠ j → m a < μ.real (uniqueCell c l a))
    (hu : ∀ a, a ≠ j → cellVolumes μ c u a < m a)
    {S : Set X} {a b : A}
    (hprice : ∀ x ∈ S, c a x + u a < c b x + l b) :
    Disjoint S (cell c v b) := by
  exact disjoint_cell_of_volume_barriers (le_cellVolumes_of_isMaxOn hc hv)
    (uniqueCell_volume_le_of_isMaxOn hc hv) hjl hju hl hu hprice

end Compact

end Posture.Laguerre
