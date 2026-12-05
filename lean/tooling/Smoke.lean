/- A dedicated goal fixture against the real project and pinned Mathlib. The marker comment
locates the goal for `make mcp-smoke` and `make beam-smoke`, independently of the library's
own proof text. Not part of any library target. -/
import Posture.Laguerre.Uniqueness

namespace Posture.Tooling

open MeasureTheory

theorem smoke_unique_up_to_constant {X A : Type*} [Fintype A] [TopologicalSpace X] [CompactSpace X]
    [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [PreconnectedSpace X] [μ.IsOpenPosMeasure] {c : A → X → ℝ} {m v w : A → ℝ}
    (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a)
    (hv : IsMaxOn (Laguerre.dual μ c m) Set.univ v)
    (hw : IsMaxOn (Laguerre.dual μ c m) Set.univ w) : ∃ t, v = fun a ↦ w a + t := by
  -- mm-mcp-smoke-goal
  exact Laguerre.exists_eq_add_const_of_isMaxOn hc hm hv hw

end Posture.Tooling
