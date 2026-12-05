import Posture.EqualVolume.Walls
import Posture.Laguerre.Laplacian
import Posture.Simplex.UniformMeasure
import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# First-order expansion of the hard cell volumes

Near the equal-volume weights `f`, the walls make the hard cell volumes
`M⁰(v) = (ν(𝕃^v_α))_α` differentiable. Their derivative is a weighted graph Laplacian `J`:
`M⁰(f + h) = 𝟏/N + J h + O(‖h‖²)`, where the weights `w_{αβ} = w_{βα} ≥ 0` have a connected
graph of positive entries. So `J` annihilates the constants and is negative definite on their
complement. A set of sites whose weights rise loses volume across its interfaces at a positive
rate. It is stated for the uniform measure `ν` on `B`, and it is not in the paper.

## Main statements

* `Posture.exists_weightedLaplacian_isBigO_cellVolumes`: the first-order expansion.
* `Posture.exists_hasFDerivAt_cellVolumes`: `J = DM⁰(f)`.
-/

open MeasureTheory Set Asymptotics
open scoped Topology

namespace Posture

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ} [Fact (3 ≤ Fintype.card ι)]

/-- **Hard volumes**. For the uniform measure `ν` on `B` and the
equal-volume weights `f`, there are symmetric nonnegative weights `w`, whose graph of positive
entries is connected, such that `M⁰(f + h) = M⁰(f) + J h + O(‖h‖²)`. Here `J` is the weighted
Laplacian of `w`, `M⁰(f) = 𝟏/N`, and `‖h‖` is the sup norm. -/
theorem exists_weightedLaplacian_isBigO_cellVolumes :
    ∃ w : Site ι k → Site ι k → ℝ, (∀ α β, w α β = w β α) ∧ (∀ α β, 0 ≤ w α β) ∧
      (SimpleGraph.fromRel fun α β ↦ 0 < w α β).Connected ∧
      (fun h : Site ι k → ℝ ↦
          Laguerre.cellVolumes (uniformMeasure ι) cost (eqVolWeights (uniformMeasure ι) + h) -
            Laguerre.cellVolumes (uniformMeasure ι) cost (eqVolWeights (uniformMeasure ι)) -
            Laguerre.weightedLaplacian w h) =O[𝓝 0] fun h ↦ ‖h‖ ^ 2 := by
  sorry

/-- The derivative of the hard cell volumes at the equal-volume weights is the weighted
Laplacian of symmetric nonnegative weights with a connected graph:
`J = DM⁰(f)`. -/
theorem exists_hasFDerivAt_cellVolumes :
    ∃ w : Site ι k → Site ι k → ℝ, (∀ α β, w α β = w β α) ∧ (∀ α β, 0 ≤ w α β) ∧
      (SimpleGraph.fromRel fun α β ↦ 0 < w α β).Connected ∧
      HasFDerivAt (Laguerre.cellVolumes (uniformMeasure ι) (cost (k := k)))
        (LinearMap.toContinuousLinearMap (Laguerre.weightedLaplacian w))
        (eqVolWeights (uniformMeasure ι)) := by
  sorry

end Posture
