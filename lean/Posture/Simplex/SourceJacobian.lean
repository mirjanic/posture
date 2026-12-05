import Posture.Simplex.FacetChart
import Posture.Simplex.UniformMeasure
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Determinant
import Mathlib.MeasureTheory.Measure.Regular

/-!
# The Jacobian of a branch of the expanding source projection

In facet coordinates excluding `i` and `j`, the source projection on the branch
where `y_j` is minimal is `z ↦ z + (∑ z - 1) 𝟏`. Its linear part is the
identity plus the all-ones matrix, with determinant `n - 1`.

The same Jacobian identity holds for ambient Hausdorff measure on the affine
facet charts, without choosing a numerical measure normalization. Closed minimum
sectors have almost disjoint images on the exit facets. Finite additivity and
inner regularity then prove expansion by at least `n - 1` for every Borel subset
of the source facet of a map satisfying the explicit branch coordinate formula.
-/

open MeasureTheory Set
open scoped ENNReal NNReal

namespace Posture.SourceJacobian

variable {K : Type*} [Fintype K] [DecidableEq K]

/-- The matrix of the branch linear part: identity plus an all-ones matrix. -/
def branchMatrix : Matrix K K ℝ :=
  1 + Matrix.replicateCol Unit (fun _ : K ↦ (1 : ℝ)) *
    Matrix.replicateRow Unit (fun _ : K ↦ (1 : ℝ))

/-- The branch linear part in chart coordinates. -/
def branchLinear : (K → ℝ) →ₗ[ℝ] (K → ℝ) :=
  Matrix.toLin' branchMatrix

/-- Every coordinate gains the sum of all coordinates. -/
theorem branchLinear_apply (z : K → ℝ) (l : K) :
    branchLinear z l = z l + ∑ m, z m := by
  simp [branchLinear, branchMatrix, Matrix.toLin'_apply,
    Matrix.mulVec, dotProduct, Matrix.mul_apply]

/-- The branch Jacobian is one more than the number of chart coordinates. -/
theorem det_branchMatrix : (branchMatrix (K := K)).det = 1 + Fintype.card K := by
  simpa [branchMatrix, dotProduct] using
    (Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit)
      (fun _ : K ↦ (1 : ℝ)) (fun _ : K ↦ (1 : ℝ)))

/-- The same determinant statement for the linear map. -/
theorem det_branchLinear : LinearMap.det (branchLinear (K := K)) = 1 + Fintype.card K := by
  rw [branchLinear, LinearMap.det_toLin', det_branchMatrix]

/-- The branch affine map in facet coordinates. -/
def branchAffine (z : K → ℝ) : K → ℝ :=
  branchLinear z - 1

/-- The projected coordinates of a branch. -/
theorem branchAffine_apply (z : K → ℝ) (l : K) :
    branchAffine z l = z l - 1 + ∑ m, z m := by
  simp only [branchAffine, Pi.sub_apply, Pi.one_apply, branchLinear_apply]
  ring

/-- Linear branches multiply chart Lebesgue measure by their determinant. -/
theorem volume_image_branchLinear (D : Set (K → ℝ)) :
    volume (branchLinear '' D) = ENNReal.ofReal (1 + Fintype.card K) * volume D := by
  rw [Measure.addHaar_image_linearMap, det_branchLinear,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + Fintype.card K)]

/-- Translation leaves the branch Jacobian unchanged. -/
theorem volume_image_branchAffine (D : Set (K → ℝ)) :
    volume (branchAffine '' D) = ENNReal.ofReal (1 + Fintype.card K) * volume D := by
  have h : branchAffine '' D = (fun z : K → ℝ ↦ z - 1) '' branchLinear '' D := by
    rw [Set.image_image]
    rfl
  rw [h, Set.image_sub_right, measure_preimage_add_right, volume_image_branchLinear]

/-- The branch Jacobian also holds for the induced Hausdorff measure on any
injective linear realization of the chart. This avoids choosing a normalization
constant relating facet-coordinate Lebesgue and Hausdorff measures. -/
theorem hausdorffMeasure_image_branchLinear
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : (K → ℝ) →ₗ[ℝ] E) (hf : Function.Injective f) (D : Set (K → ℝ)) :
    μH[(Fintype.card K : ℝ)] (f '' (branchLinear '' D)) =
      ENNReal.ofReal (1 + Fintype.card K) * μH[(Fintype.card K : ℝ)] (f '' D) := by
  let e := LinearEquiv.ofInjective f hf
  let g : f.range →ₗ[ℝ] f.range := e.toLinearMap ∘ₗ branchLinear ∘ₗ e.symm.toLinearMap
  have hdim : Module.finrank ℝ f.range = Fintype.card K := by
    rw [LinearMap.finrank_range_of_inj hf, Module.finrank_pi]
  have hiso (S : Set f.range) :
      μH[(Fintype.card K : ℝ)] ((fun x : f.range ↦ (x : E)) '' S) =
        μH[(Fintype.card K : ℝ)] S :=
    isometry_subtype_coe.hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)) S
  have htarget : f '' (branchLinear '' D) =
      (fun x : f.range ↦ (x : E)) '' (g '' (e '' D)) := by
    simp only [Set.image_image]
    congr 1
    funext z
    simp [g, e]
  have hsource : f '' D = (fun x : f.range ↦ (x : E)) '' (e '' D) := by
    simp [Set.image_image, e]
  rw [htarget, hsource, hiso, hiso]
  have hdet : LinearMap.det g = 1 + Fintype.card K := by
    change LinearMap.det (e.toLinearMap ∘ₗ branchLinear ∘ₗ e.symm.toLinearMap) = _
    rw [LinearMap.det_conj, det_branchLinear]
  rw [← hdim, Measure.addHaar_image_linearMap, hdet,
    abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 + Fintype.card K)]
  rw [hdim]

/-- The Jacobian survives affine realization of a chart and the translation
in the source branch. -/
theorem hausdorffMeasure_image_affine_branch
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    (f : (K → ℝ) →ₗ[ℝ] E) (hf : Function.Injective f) (b : E) (D : Set (K → ℝ)) :
    μH[(Fintype.card K : ℝ)] ((fun z ↦ f z + b) '' (branchAffine '' D)) =
      ENNReal.ofReal (1 + Fintype.card K) *
        μH[(Fintype.card K : ℝ)] ((fun z ↦ f z + b) '' D) := by
  have htrans (S : Set E) (a : E) :
      μH[(Fintype.card K : ℝ)] ((fun x ↦ x + a) '' S) =
        μH[(Fintype.card K : ℝ)] S :=
    (isometry_add_right a).hausdorffMeasure_image (Or.inl (Nat.cast_nonneg _)) S
  have htarget : (fun z ↦ f z + b) '' (branchAffine '' D) =
      (fun x ↦ x + (b - f 1)) '' (f '' (branchLinear '' D)) := by
    simp only [Set.image_image]
    congr 1
    funext z
    simp only [branchAffine, map_sub]
    abel
  have hsource : (fun z ↦ f z + b) '' D = (fun x ↦ x + b) '' (f '' D) := by
    rw [Set.image_image]
  rw [htarget, hsource, htrans, htrans, hausdorffMeasure_image_branchLinear f hf]

section FacetCoordinates

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {i j : ι}

/-- The ambient linear formula for the source branch from `F_i` to `F_j`. -/
def ambientBranch (i j : ι) (y : ι → ℝ) : ι → ℝ :=
  fun l ↦ y l + y j * (ray i l : ℝ)

/-- Exchange two ambient coordinates. -/
def swapCoordinates (i j : ι) (y : ι → ℝ) : ι → ℝ :=
  fun l ↦ y (Equiv.swap i j l)

/-- Coordinate exchange preserves the ambient sup metric. -/
theorem isometry_swapCoordinates (i j : ι) : Isometry (swapCoordinates i j) := by
  intro y z
  simp_rw [edist_pi_def, Finset.sup_univ_eq_iSup, swapCoordinates]
  exact Equiv.iSup_comp (g := fun l ↦ edist (y l) (z l)) (Equiv.swap i j)

/-- The total coordinate sum after the chart branch. -/
theorem sum_branchAffine (z : K → ℝ) :
    ∑ l, branchAffine z l = (1 + Fintype.card K) * (∑ l, z l) - Fintype.card K := by
  simp only [branchAffine_apply, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  ring

/-- Swapping the source and exit coordinates realizes the ambient branch in
the same affine chart as its source. -/
theorem swap_ambientBranch_chart (hij : i ≠ j) (z : FacetChart.Idx i j → ℝ) :
    swapCoordinates i j (ambientBranch i j (FacetChart.chart i j z)) =
      FacetChart.chart i j (branchAffine z) := by
  funext l
  by_cases hli : l = i
  · subst l
    simp [swapCoordinates, ambientBranch, ray, hij.symm, FacetChart.chart_apply_left hij]
  by_cases hlj : l = j
  · subst l
    simp only [swapCoordinates, Equiv.swap_apply_right, ambientBranch, ray, ↓reduceIte,
      Int.cast_sub, Int.cast_natCast, Int.cast_one, FacetChart.chart_apply_left hij,
      zero_add, FacetChart.chart_apply_right, sum_branchAffine]
    rw [FacetChart.card_idx_real hij]
    ring
  · have hl : l ∈ FacetChart.Idx i j := FacetChart.mem_idx.2 ⟨hlj, hli⟩
    simp only [swapCoordinates, Equiv.swap_apply_of_ne_of_ne hli hlj, ambientBranch,
      ray, ite_eq_right hli, Int.cast_sub, Int.cast_zero, Int.cast_one,
      FacetChart.chart_apply_of_mem _ hl, FacetChart.chart_apply_right,
      branchAffine_apply]
    ring

/-- In the `n - 2` facet coordinates, the branch determinant is `n - 1`. -/
theorem det_branchLinear_facet (hij : i ≠ j) :
    LinearMap.det (branchLinear (K := FacetChart.Idx i j)) =
      (Fintype.card ι : ℝ) - 1 := by
  rw [det_branchLinear, FacetChart.card_idx_real hij]
  ring

/-- The affine branch expands facet-coordinate Lebesgue volume by `n - 1`. -/
theorem volume_image_branchAffine_facet (hij : i ≠ j)
    (D : Set (FacetChart.Idx i j → ℝ)) :
    volume (branchAffine '' D) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) * volume D := by
  rw [volume_image_branchAffine, FacetChart.card_idx_real hij]
  congr 2
  ring

/-- Applying the affine branch to facet coordinates subtracts the omitted
minimal coordinate from each retained coordinate. -/
theorem branchAffine_proj_chart (z : FacetChart.Idx i j → ℝ) (l : FacetChart.Idx i j) :
    branchAffine z l = FacetChart.chart i j z l - FacetChart.chart i j z j := by
  rw [branchAffine_apply, FacetChart.chart_apply_coe, FacetChart.chart_apply_right]
  ring

/-- The linear facet chart is injective because every retained coordinate is
unchanged. -/
theorem injective_chartLinear : Function.Injective (FacetChart.chartLinear i j) := by
  intro x y h
  funext l
  have hl := congrFun h (l : ι)
  simpa only [FacetChart.chartLinear, LinearMap.pi_apply, dite_eq_left l.property,
    LinearMap.proj_apply] using hl

/-- Exact Hausdorff scaling on the affine facet chart. It needs no comparison
constant between Hausdorff and coordinate Lebesgue measures. -/
theorem hausdorffMeasure_image_branchAffine_chart (hij : i ≠ j)
    (D : Set (FacetChart.Idx i j → ℝ)) :
    μH[(Fintype.card ι : ℝ) - 2] ((FacetChart.chart i j) '' (branchAffine '' D)) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) *
        μH[(Fintype.card ι : ℝ) - 2] ((FacetChart.chart i j) '' D) := by
  have h := hausdorffMeasure_image_affine_branch (FacetChart.chartLinear i j)
    injective_chartLinear (Pi.single j 1) D
  change μH[(Fintype.card (FacetChart.Idx i j) : ℝ)]
    ((FacetChart.chart i j) '' (branchAffine '' D)) =
      ENNReal.ofReal (1 + Fintype.card (FacetChart.Idx i j)) *
        μH[(Fintype.card (FacetChart.Idx i j) : ℝ)] ((FacetChart.chart i j) '' D) at h
  rw [FacetChart.card_idx_real hij] at h
  have hfactor : (1 : ℝ) + ((Fintype.card ι : ℝ) - 2) = (Fintype.card ι : ℝ) - 1 := by ring
  simpa only [hfactor] using h

/-- The ambient source-to-exit branch has the same determinant. The coordinate
swap is an isometry, used only to compare facet measure normalizations. -/
theorem hausdorffMeasure_image_ambientBranch_chart (hij : i ≠ j)
    (D : Set (FacetChart.Idx i j → ℝ)) :
    μH[(Fintype.card ι : ℝ) - 2]
        (ambientBranch i j '' ((FacetChart.chart i j) '' D)) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) *
        μH[(Fintype.card ι : ℝ) - 2] ((FacetChart.chart i j) '' D) := by
  have hdim : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := by
    have hcard : (2 : ℝ) ≤ Fintype.card ι := by
      exact_mod_cast FacetChart.two_le_card hij
    linarith
  have hiso := (isometry_swapCoordinates i j).hausdorffMeasure_image (Or.inl hdim)
    (ambientBranch i j '' ((FacetChart.chart i j) '' D))
  have himage : swapCoordinates i j ''
      (ambientBranch i j '' ((FacetChart.chart i j) '' D)) =
      (FacetChart.chart i j) '' (branchAffine '' D) := by
    simp only [Set.image_image]
    congr 1
    funext z
    exact swap_ambientBranch_chart hij z
  rw [← hiso, himage, hausdorffMeasure_image_branchAffine_chart hij]

/-- Exact branch Hausdorff scaling for every subset of the source affine facet
plane, without a measurability hypothesis. -/
theorem hausdorffMeasure_image_ambientBranch (hij : i ≠ j)
    {S : Set (ι → ℝ)} (hS : S ⊆ FacetChart.hyperplane i) :
    μH[(Fintype.card ι : ℝ) - 2] (ambientBranch i j '' S) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) *
        μH[(Fintype.card ι : ℝ) - 2] S := by
  have hchart : (FacetChart.chart i j) '' ((FacetChart.proj i j) '' S) = S := by
    ext y
    constructor
    · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
      simpa only [FacetChart.chart_proj hij (hS hx)] using hx
    · intro hy
      exact ⟨FacetChart.proj i j y, ⟨y, hy, rfl⟩, FacetChart.chart_proj hij (hS hy)⟩
  simpa only [hchart] using hausdorffMeasure_image_ambientBranch_chart hij
    ((FacetChart.proj i j) '' S)

/-- An actual boundary-valued map agreeing with one source branch expands the
uniform boundary measure by `n - 1` on that branch. Only its coordinate formula
is assumed; the measure identity is proved. -/
theorem uniformMeasure_image_of_branch [Fact (3 ≤ Fintype.card ι)]
    (hij : i ≠ j) (T : SimplexBoundary ι → SimplexBoundary ι)
    {S : Set (SimplexBoundary ι)} (hS : S ⊆ SimplexBoundary.facet i)
    (hT : ∀ y ∈ S, ∀ l, T y l = ambientBranch i j (y : ι → ℝ) l) :
    uniformMeasure ι (T '' S) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) * uniformMeasure ι S := by
  let coeB : SimplexBoundary ι → (ι → ℝ) := fun y ↦ y
  have hplane : coeB '' S ⊆ FacetChart.hyperplane i := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨hS hy, y.sum_eq_one⟩
  have himage : coeB '' (T '' S) = ambientBranch i j '' (coeB '' S) := by
    simp only [Set.image_image]
    apply Set.image_congr
    intro y hy
    funext l
    exact hT y hy l
  have hhaus : μH[(Fintype.card ι : ℝ) - 2] (T '' S) =
      ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) *
        μH[(Fintype.card ι : ℝ) - 2] S := by
    rw [← hausdorffMeasure_image_coe facetDim_pos.le (T '' S)]
    change μH[(Fintype.card ι : ℝ) - 2] (coeB '' (T '' S)) = _
    rw [himage, hausdorffMeasure_image_ambientBranch hij hplane,
      hausdorffMeasure_image_coe facetDim_pos.le S]
  simp only [uniformMeasure, Measure.smul_apply, smul_eq_mul]
  rw [hhaus, mul_left_comm]

end FacetCoordinates

section FiniteBranches

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The closed sector where coordinate `j` is a minimum away from `i`. -/
def minimumSector (i j : ι) : Set (SimplexBoundary ι) :=
  {y | y ∈ SimplexBoundary.facet i ∧ ∀ l, l ≠ i → y j ≤ y l}

omit [DecidableEq ι] in
theorem isClosed_minimumSector (i j : ι) : IsClosed (minimumSector i j) := by
  have hall : IsClosed {y : SimplexBoundary ι | ∀ l, l ≠ i → y j ≤ y l} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun l ↦ isClosed_iInter fun _ : l ≠ i ↦
      isClosed_le (SimplexBoundary.continuous_apply_coe j)
        (SimplexBoundary.continuous_apply_coe l)
  exact (isClosed_eq (SimplexBoundary.continuous_apply_coe i) continuous_const).inter hall

/-- A map has the source projection's formula on every closed branch. -/
def HasBranchFormula (i : ι) (T : SimplexBoundary ι → SimplexBoundary ι) : Prop :=
  ∀ j, j ≠ i → ∀ y ∈ minimumSector i j, ∀ l,
    T y l = ambientBranch i j (y : ι → ℝ) l

omit [DecidableEq ι] in
/-- The weak-minimum sectors cover any subset of the source facet. -/
theorem eq_iUnion_inter_minimumSector [Nontrivial ι] {i : ι}
    {S : Set (SimplexBoundary ι)} (hS : S ⊆ SimplexBoundary.facet i) :
    S = ⋃ j : {j : ι // j ≠ i}, S ∩ minimumSector i j := by
  ext y
  constructor
  · intro hy
    have : Nonempty {j : ι // j ≠ i} := by
      obtain ⟨j, hj⟩ := exists_ne i
      exact ⟨⟨j, hj⟩⟩
    obtain ⟨j, hj⟩ := Finite.exists_min (fun j : {j : ι // j ≠ i} ↦ y j)
    exact mem_iUnion.2 ⟨j, hy, hS hy, fun l hl ↦ hj ⟨l, hl⟩⟩
  · intro hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 hy
    exact hj.1

/-- Source-projection maps send every null subset of their source facet to a
null set. No measurability of the subset is required. -/
theorem uniformMeasure_image_null [Nontrivial ι] [Fact (3 ≤ Fintype.card ι)]
    {i : ι} {T : SimplexBoundary ι → SimplexBoundary ι} (hT : HasBranchFormula i T)
    {S : Set (SimplexBoundary ι)} (hS : S ⊆ SimplexBoundary.facet i)
    (hnull : uniformMeasure ι S = 0) : uniformMeasure ι (T '' S) = 0 := by
  have hcover : T '' S = ⋃ j : {j : ι // j ≠ i}, T '' (S ∩ minimumSector i j) := by
    conv_lhs => rw [eq_iUnion_inter_minimumSector hS]
    exact image_iUnion
  rw [hcover]
  apply le_antisymm _ bot_le
  apply (measure_iUnion_fintype_le _ _).trans
  apply le_of_eq
  apply Finset.sum_eq_zero
  intro j _
  rw [uniformMeasure_image_of_branch (Ne.symm j.2) T
    (fun y hy ↦ hy.2.1) (fun y hy ↦ hT j j.2 y hy.2),
    measure_mono_null inter_subset_left hnull, mul_zero]

/-- A branch is continuous on its closed minimum sector. -/
theorem HasBranchFormula.continuousOn_sector {i j : ι}
    {T : SimplexBoundary ι → SimplexBoundary ι} (hT : HasBranchFormula i T) (hji : j ≠ i) :
    ContinuousOn T (minimumSector i j) := by
  have hcont : Continuous (fun y : SimplexBoundary ι ↦ ambientBranch i j (y : ι → ℝ)) :=
    continuous_pi fun l ↦ (SimplexBoundary.continuous_apply_coe l).add
      ((SimplexBoundary.continuous_apply_coe j).mul continuous_const)
  apply SimplexBoundary.isometry_coe.isEmbedding.isInducing.continuousOn_iff.2
  exact hcont.continuousOn.congr fun y hy ↦ funext (hT j hji y hy)

/-- The image of a compact sector piece is compact. -/
theorem HasBranchFormula.isCompact_image_inter_sector {i j : ι}
    {T : SimplexBoundary ι → SimplexBoundary ι} (hT : HasBranchFormula i T) (hji : j ≠ i)
    {E : Set (SimplexBoundary ι)} (hE : IsCompact E) :
    IsCompact (T '' (E ∩ minimumSector i j)) :=
  (hE.inter_right (isClosed_minimumSector i j)).image_of_continuousOn
    ((hT.continuousOn_sector hji).mono inter_subset_right)

/-- A source branch exits through its designated facet. -/
theorem HasBranchFormula.image_inter_sector_subset_facet {i j : ι}
    {T : SimplexBoundary ι → SimplexBoundary ι} (hT : HasBranchFormula i T) (hji : j ≠ i)
    (E : Set (SimplexBoundary ι)) :
    T '' (E ∩ minimumSector i j) ⊆ SimplexBoundary.facet j := by
  rintro _ ⟨y, hy, rfl⟩
  change T y j = 0
  rw [hT j hji y hy.2 j]
  simp [ambientBranch, ray, hji]

/-- The full source projection expands every compact subset of its source
facet by at least `n - 1`. -/
theorem uniformMeasure_image_compact_ge [Nontrivial ι] [Fact (3 ≤ Fintype.card ι)]
    {i : ι} {T : SimplexBoundary ι → SimplexBoundary ι} (hT : HasBranchFormula i T)
    {E : Set (SimplexBoundary ι)} (hE : IsCompact E) (hEi : E ⊆ SimplexBoundary.facet i) :
    ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) * uniformMeasure ι E ≤
      uniformMeasure ι (T '' E) := by
  let pieces : {j : ι // j ≠ i} → Set (SimplexBoundary ι) :=
    fun j ↦ T '' (E ∩ minimumSector i j)
  have hcover : T '' E = ⋃ j, pieces j := by
    conv_lhs => rw [eq_iUnion_inter_minimumSector hEi]
    exact image_iUnion
  have hmeas (j : {j : ι // j ≠ i}) : MeasurableSet (pieces j) :=
    (hT.isCompact_image_inter_sector j.2 hE).measurableSet
  have hdis : Pairwise (fun j l ↦ AEDisjoint (uniformMeasure ι) (pieces j) (pieces l)) := by
    intro j l hjl
    have hjl' : (j : ι) ≠ l := fun h ↦ hjl (Subtype.ext h)
    exact measure_mono_null
      (inter_subset_inter (hT.image_inter_sector_subset_facet j.2 E)
        (hT.image_inter_sector_subset_facet l.2 E)) (measure_facet_inter_facet hjl')
  have htarget : uniformMeasure ι (T '' E) = ∑ j, uniformMeasure ι (pieces j) := by
    rw [hcover, measure_iUnion₀ hdis (fun j ↦ (hmeas j).nullMeasurableSet), tsum_fintype]
  have hsource : uniformMeasure ι E ≤
      ∑ j : {j : ι // j ≠ i}, uniformMeasure ι (E ∩ minimumSector i j) := by
    conv_lhs => rw [eq_iUnion_inter_minimumSector hEi]
    exact measure_iUnion_fintype_le _ _
  rw [htarget]
  calc
    _ ≤ ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) *
        ∑ j : {j : ι // j ≠ i}, uniformMeasure ι (E ∩ minimumSector i j) :=
      mul_le_mul' le_rfl hsource
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      exact (uniformMeasure_image_of_branch (Ne.symm j.2) T
        (fun y hy ↦ hy.2.1) (fun y hy ↦ hT j j.2 y hy.2)).symm

/-- Inner regularity extends the concrete expansion from compact subsets to
every Borel subset of the source facet. -/
theorem uniformMeasure_image_ge [Nontrivial ι] [Fact (3 ≤ Fintype.card ι)]
    {i : ι} {T : SimplexBoundary ι → SimplexBoundary ι} (hT : HasBranchFormula i T)
    {E : Set (SimplexBoundary ι)} (hE : MeasurableSet E)
    (hEi : E ⊆ SimplexBoundary.facet i) :
    ENNReal.ofReal ((Fintype.card ι : ℝ) - 1) * uniformMeasure ι E ≤
      uniformMeasure ι (T '' E) := by
  rw [hE.measure_eq_iSup_isCompact_of_ne_top (measure_ne_top _ _)]
  simp only [ENNReal.mul_iSup]
  refine iSup_le fun K ↦ iSup_le fun hKE ↦ iSup_le fun hK ↦ ?_
  exact (uniformMeasure_image_compact_ge hT hK (hKE.trans hEi)).trans
    (measure_mono (image_mono hKE))

end FiniteBranches

end Posture.SourceJacobian
