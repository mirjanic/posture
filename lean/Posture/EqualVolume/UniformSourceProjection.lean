import Posture.EqualVolume.SourceProjection
import Posture.Simplex.SourceJacobian

/-!
# The symmetry-free route for the uniform simplex measure

This specializes the source projection to the actual uniform measure. The sites
remain the original degree-`k` monomial basis, with no upper bound on `k`.
-/

open Set MeasureTheory

namespace Posture.SourceProjection

open SimplexBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι]

/-- All choices of a least coordinate give the same projection point. -/
theorem project_hasBranchFormula (i : ι) :
    SourceJacobian.HasBranchFormula i (project i) := by
  intro j hji y hy l
  have hmin : y (least i y) = y j :=
    le_antisymm (least_le i y j hji) (hy.2 (least i y) (least_ne i y))
  rw [project_eq_point hy.1, point_apply, hmin]
  rfl

variable [Fact (3 ≤ Fintype.card ι)]

/-- The actual simplex projection expands the actual uniform facet measure. -/
theorem uniformMeasure_real_image_ge (i : ι) {E : Set (SimplexBoundary ι)}
    (hE : MeasurableSet E) (hEi : E ⊆ facet i) :
    ((Fintype.card ι : ℝ) - 1) * (uniformMeasure ι).real E ≤
      (uniformMeasure ι).real (project i '' E) := by
  have hn : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 1 := by
    have hcard : (3 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast (Fact.out : 3 ≤ Fintype.card ι)
    linarith
  have h := SourceJacobian.uniformMeasure_image_ge (project_hasBranchFormula i) hE hEi
  have hreal := ENNReal.toReal_mono (measure_ne_top _ _) h
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hn, Measure.real] using hreal

/-- Every optimizer has null overlaps for the original monomial sites in every degree.
The proof uses source expansion and contains no permutation-invariance hypothesis. -/
theorem nullTies_of_isMaxOn_uniform_sourceProjection {k : ℕ} {v : Site ι k → ℝ}
    (hv : IsMaxOn (dualE (uniformMeasure ι)) univ v) :
    Laguerre.NullTies (uniformMeasure ι) cost v := by
  have hcard : (3 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Fact.out : 3 ≤ Fintype.card ι)
  exact nullTies_of_isMaxOn_of_facetExpansion (by simp) (by linarith)
    (fun i _ hE hEi ↦ uniformMeasure_real_image_ge i hE hEi) hv

/-- Every optimizer solves the monomial equal-volume problem, without the old
symmetric-maximizer construction. -/
theorem isEqualVolume_of_isMaxOn_uniform_sourceProjection {k : ℕ} {v : Site ι k → ℝ}
    (hv : IsMaxOn (dualE (uniformMeasure ι)) univ v) :
    IsEqualVolume (uniformMeasure ι) v :=
  Laguerre.cellVolumes_eq_of_isMaxOn continuous_cost sum_targetVolume hv
    (nullTies_of_isMaxOn_uniform_sourceProjection hv)

/-- The source-projection construction supplies equal-volume weights on the original
monomial basis for every degree, together with optimality and null overlaps. -/
theorem exists_isEqualVolume_uniform_sourceProjection (k : ℕ) :
    ∃ v : Site ι k → ℝ, IsEqualVolume (uniformMeasure ι) v ∧
      IsMaxOn (dualE (uniformMeasure ι)) univ v ∧
      Laguerre.NullTies (uniformMeasure ι) cost v := by
  have hcard : (3 : ℝ) ≤ Fintype.card ι := by
    exact_mod_cast (Fact.out : 3 ≤ Fintype.card ι)
  obtain ⟨v, hvol, hv⟩ := exists_isEqualVolume_of_facetExpansion (ν := uniformMeasure ι)
    (k := k) (by simp) (by linarith)
    (fun i _ hE hEi ↦ uniformMeasure_real_image_ge i hE hEi)
  exact ⟨v, hvol, hv, nullTies_of_isMaxOn_uniform_sourceProjection hv⟩

end Posture.SourceProjection
