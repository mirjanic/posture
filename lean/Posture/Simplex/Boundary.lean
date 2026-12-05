import Mathlib.Analysis.Convex.Intrinsic
import Mathlib.Analysis.Convex.PathConnected
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineMap
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Pi
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Group.Arithmetic
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.MetricSpace.IsometricSMul
import Mathlib.Topology.MetricSpace.Isometry

/-!
# The boundary of the standard simplex

The standard simplex `Δ = {y ∈ ℝ^ι | y ≥ 0, ∑ y = 1}` spans the hyperplane `V = {∑ y = 1}`.
Its boundary in `V` is `B = ∂Δ`: the points of `Δ` with a vanishing coordinate. In the paper
`B` is the essential skeleton on which the Laguerre cells live. It is the union of the facets
`F_i = {y ∈ B | y_i = 0}`, each of dimension `d = n - 2` where `n = |ι|`. Coordinate
permutations act on `B` by isometries of the sup metric and permute the facets.

We work with `B` as a type, `Posture.SimplexBoundary ι`, so that measures on `B` are
measures on a compact metric space. Its points coerce to functions `ι → ℝ`.

## Main definitions

* `Posture.simplex ι`, `Posture.simplexBoundary ι`: the sets `Δ` and `B` in `ι → ℝ`.
* `Posture.SimplexBoundary ι`: the type of points of `B`.
* `Posture.SimplexBoundary.facet i`: the facet `F_i`.
* `Posture.SimplexBoundary.facetInterior i`, `Posture.SimplexBoundary.ridgeInterior i j`:
  the relative interiors of `F_i` and of the ridge `F_i ∩ F_j`.
* `Posture.SimplexBoundary.facetDirection i`: the direction of the affine span of `F_i`.
* `Posture.SimplexBoundary.vertex i`: the vertex `e_i`.
* The action of `Equiv.Perm ι` on `B` by `(σ • y) i = y (σ⁻¹ i)`, by isometries.

## Main statements

* `Posture.intrinsicFrontier_simplex`: `B` is the relative boundary of `Δ`.
* `Posture.isPreconnected_simplexBoundary`: `B` is connected when `n ≥ 3`.

## Implementation notes

Mathlib's set-valued `stdSimplex` is deprecated in favour of a structure that is not a subset of
`ι → ℝ`. So we define the simplex directly as a set.
-/

open Set Filter
open scoped Topology

namespace Posture

variable (ι : Type*) [Fintype ι]

/-- The standard simplex `Δ = {y : ι → ℝ | y ≥ 0, ∑ y = 1}`. -/
def simplex : Set (ι → ℝ) :=
  {y | (∀ i, 0 ≤ y i) ∧ ∑ i, y i = 1}

/-- The boundary `B = ∂Δ` of the standard simplex inside the hyperplane `V = {∑ y = 1}`: the
points of the simplex with a vanishing coordinate. See `Posture.intrinsicFrontier_simplex`. -/
def simplexBoundary : Set (ι → ℝ) :=
  {y | y ∈ simplex ι ∧ ∃ i, y i = 0}

variable {ι}

/-- The facet `F_i` as a subset of `ι → ℝ`. -/
def facetSet (i : ι) : Set (ι → ℝ) :=
  {y | y ∈ simplex ι ∧ y i = 0}

/-- With at least three coordinates, any two indices miss a third. -/
theorem exists_ne_ne (h : 3 ≤ Fintype.card ι) (i j : ι) : ∃ l, l ≠ i ∧ l ≠ j := by
  classical
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  have hsub : (Finset.univ : Finset ι) ⊆ {i, j} := fun l _ ↦ by
    by_cases hl : l = i
    · simp [hl]
    · simp [hcon l hl]
  have := (Finset.card_le_card hsub).trans (Finset.card_insert_le i {j})
  simp only [Finset.card_univ, Finset.card_singleton] at this
  omega

theorem isClosed_simplex : IsClosed (simplex ι) := by
  have h : IsClosed {y : ι → ℝ | ∀ i, 0 ≤ y i} := by
    simp only [ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_le continuous_const (continuous_apply i)
  exact h.inter (isClosed_eq (continuous_finsetSum _ fun i _ ↦ continuous_apply i)
    continuous_const)

theorem simplex_subset_pi_Icc : simplex ι ⊆ univ.pi fun _ ↦ Icc (0 : ℝ) 1 := fun _ hy i _ ↦
  ⟨hy.1 i, (Finset.single_le_sum (fun j _ ↦ hy.1 j) (Finset.mem_univ i)).trans_eq hy.2⟩

theorem isClosed_simplexBoundary : IsClosed (simplexBoundary ι) := by
  have : simplexBoundary ι = simplex ι ∩ ⋃ i, {y | y i = 0} := by
    ext
    simp [simplexBoundary]
  rw [this]
  exact isClosed_simplex.inter
    (isClosed_iUnion_of_finite fun i ↦ isClosed_eq (continuous_apply i) continuous_const)

variable (ι) in
/-- `B` is compact. -/
theorem isCompact_simplexBoundary : IsCompact (simplexBoundary ι) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset isClosed_simplexBoundary
    fun _ hy ↦ simplex_subset_pi_Icc hy.1

/-- `B` is the union of its facets. -/
theorem simplexBoundary_eq_iUnion_facetSet : simplexBoundary ι = ⋃ i, facetSet i := by
  ext
  simp [simplexBoundary, facetSet]

/-- Each facet is convex. -/
theorem convex_facetSet (i : ι) : Convex ℝ (facetSet i) := by
  intro x hx y hy a b ha hb hab
  refine ⟨⟨fun j ↦ ?_, ?_⟩, ?_⟩
  · simpa using add_nonneg (mul_nonneg ha (hx.1.1 j)) (mul_nonneg hb (hy.1.1 j))
  · simp [Finset.sum_add_distrib, ← Finset.mul_sum, hx.1.2, hy.1.2, hab]
  · simp [hx.2, hy.2]

omit [Fintype ι] in
/-- The coordinates of a vertex `e_i` are nonnegative. -/
theorem single_one_nonneg [DecidableEq ι] (i j : ι) : 0 ≤ (Pi.single i 1 : ι → ℝ) j := by
  rw [Pi.single_apply]
  split_ifs <;> norm_num

/-- The vertex `e_i` lies in the simplex. -/
theorem single_mem_simplex [DecidableEq ι] (i : ι) : (Pi.single i 1 : ι → ℝ) ∈ simplex ι :=
  ⟨single_one_nonneg i, by simp⟩

/-- With at least three coordinates, any two facets meet. -/
theorem facetSet_inter_facetSet_nonempty (h : 3 ≤ Fintype.card ι) (i j : ι) :
    (facetSet i ∩ facetSet j).Nonempty := by
  classical
  obtain ⟨l, hli, hlj⟩ := exists_ne_ne h i j
  exact ⟨Pi.single l 1, ⟨single_mem_simplex l, by simp [hli.symm]⟩,
    ⟨single_mem_simplex l, by simp [hlj.symm]⟩⟩

variable (ι) in
/-- `B` is connected when there are at least three coordinates: it is then a sphere of dimension
`n - 2 ≥ 1`. -/
theorem isPreconnected_simplexBoundary (h : 3 ≤ Fintype.card ι) :
    IsPreconnected (simplexBoundary ι) := by
  classical
  rw [simplexBoundary_eq_iUnion_facetSet]
  exact IsPreconnected.iUnion_of_reflTransGen (fun i ↦ (convex_facetSet i).isPreconnected)
    fun i j ↦ Relation.ReflTransGen.single (facetSet_inter_facetSet_nonempty h i j)

/-- The vertex `e_i` lies on `B` when `n ≥ 2`. -/
theorem single_mem_simplexBoundary [DecidableEq ι] [Nontrivial ι] (i : ι) :
    Pi.single i (1 : ℝ) ∈ simplexBoundary ι := by
  obtain ⟨j, hj⟩ := exists_ne i
  exact ⟨single_mem_simplex i, j, by simp [hj]⟩

variable (ι) in
/-- `B` is nonempty when there are at least two coordinates. -/
theorem simplexBoundary_nonempty [Nontrivial ι] : (simplexBoundary ι).Nonempty := by
  classical
  exact ⟨_, single_mem_simplexBoundary (Classical.arbitrary ι)⟩

/-- The affine span of `Δ` lies in the hyperplane `V = {∑ y = 1}`. -/
theorem sum_eq_one_of_mem_affineSpan_simplex {z : ι → ℝ} (hz : z ∈ affineSpan ℝ (simplex ι)) :
    ∑ l, z l = 1 := by
  have := AffineMap.eqOn_affineSpan
    (f := (∑ l, LinearMap.proj l : (ι → ℝ) →ₗ[ℝ] ℝ).toAffineMap)
    (g := AffineMap.const ℝ (ι → ℝ) (1 : ℝ)) (fun y hy ↦ by simpa using hy.2) hz
  simpa using this

/-- A point of the relative interior of `Δ` has no vanishing coordinate: moving it along
`e_j - e_i`, within the affine span of `Δ`, makes its `i`-th coordinate negative. -/
theorem ne_zero_of_mem_intrinsicInterior_simplex [Nontrivial ι] {y : ι → ℝ}
    (hy : y ∈ intrinsicInterior ℝ (simplex ι)) (i : ι) : y i ≠ 0 := by
  classical
  intro hi
  obtain ⟨ŷ, hŷ, rfl⟩ := mem_intrinsicInterior.1 hy
  obtain ⟨j, hj⟩ := exists_ne i
  have hdir : (Pi.single j 1 - Pi.single i 1 : ι → ℝ) ∈ (affineSpan ℝ (simplex ι)).direction := by
    rw [direction_affineSpan]
    exact vsub_mem_vectorSpan ℝ (single_mem_simplex j) (single_mem_simplex i)
  let q : ℝ → affineSpan ℝ (simplex ι) := fun t ↦
    ⟨t • (Pi.single j 1 - Pi.single i 1 : ι → ℝ) +ᵥ (ŷ : ι → ℝ),
      AffineSubspace.vadd_mem_of_mem_direction (Submodule.smul_mem _ t hdir) ŷ.2⟩
  have hq : Continuous q := Continuous.subtype_mk (by simp only [vadd_eq_add]; fun_prop) _
  have hq0 : q 0 = ŷ := Subtype.ext (by simp [q])
  have hev : ∀ᶠ t in 𝓝 (0 : ℝ), q t ∈ ((↑) ⁻¹' simplex ι : Set (affineSpan ℝ (simplex ι))) :=
    hq.continuousAt.preimage_mem_nhds (by rw [hq0]; exact mem_interior_iff_mem_nhds.1 hŷ)
  obtain ⟨t, ht, htpos⟩ := ((hev.filter_mono nhdsWithin_le_nhds).and
    (self_mem_nhdsWithin : Ioi (0 : ℝ) ∈ 𝓝[>] 0)).exists
  have : (0 : ℝ) ≤ t * ((Pi.single j 1 : ι → ℝ) i - (Pi.single i 1 : ι → ℝ) i) + (ŷ : ι → ℝ) i :=
    ht.1 i
  simp only [Pi.single_eq_same, Pi.single_eq_of_ne hj.symm, hi] at this
  linarith [show (0 : ℝ) < t from htpos]

/-- A point of `Δ` with no vanishing coordinate lies in the relative interior of `Δ`: the points
of the affine span within `min_l y_l` of it stay in `Δ`. -/
theorem mem_intrinsicInterior_simplex [Nonempty ι] {y : ι → ℝ} (hy : y ∈ simplex ι)
    (hpos : ∀ i, y i ≠ 0) : y ∈ intrinsicInterior ℝ (simplex ι) := by
  obtain ⟨l₀, hl₀⟩ := Finite.exists_min y
  have hr : 0 < y l₀ := lt_of_le_of_ne (hy.1 l₀) (Ne.symm (hpos l₀))
  refine mem_intrinsicInterior.2 ⟨⟨y, subset_affineSpan ℝ _ hy⟩, mem_interior_iff_mem_nhds.2
    (Metric.mem_nhds_iff.2 ⟨y l₀, hr, fun z hz ↦
      ⟨fun l ↦ ?_, sum_eq_one_of_mem_affineSpan_simplex z.2⟩⟩), rfl⟩
  have h1 := (dist_le_pi_dist (z : ι → ℝ) y l).trans_lt (Metric.mem_ball.1 hz)
  rw [Real.dist_eq] at h1
  linarith [hl₀ l, neg_abs_le ((z : ι → ℝ) l - y l)]

variable (ι) in
/-- `B` is the boundary of `Δ` relative to its affine span `V`. -/
theorem intrinsicFrontier_simplex (h : 2 ≤ Fintype.card ι) :
    intrinsicFrontier ℝ (simplex ι) = simplexBoundary ι := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rw [← closure_sdiff_intrinsicInterior, (isClosed_simplex (ι := ι)).closure_eq]
  ext y
  simp only [simplexBoundary, Set.mem_sdiff, mem_ofPred_eq]
  refine and_congr_right fun hy ↦ ⟨fun hint ↦ by_contra fun hcon ↦ hint ?_,
    fun ⟨i, hi⟩ hint ↦ ne_zero_of_mem_intrinsicInterior_simplex hint i hi⟩
  simp only [not_exists] at hcon
  exact mem_intrinsicInterior_simplex hy hcon

variable (ι) in
/-- The simplex boundary `B` as a type, with the subspace metric of `ι → ℝ` (the sup metric).
Its points coerce to functions `ι → ℝ`, so `y i` is the `i`-th coordinate of `y`. -/
def SimplexBoundary : Type _ :=
  {y : ι → ℝ // y ∈ simplexBoundary ι}

namespace SimplexBoundary

instance : FunLike (SimplexBoundary ι) ι ℝ where
  coe y := Subtype.val (p := (· ∈ simplexBoundary ι)) y
  coe_injective := Subtype.val_injective

instance : MetricSpace (SimplexBoundary ι) :=
  inferInstanceAs (MetricSpace {y : ι → ℝ // y ∈ simplexBoundary ι})

instance : MeasurableSpace (SimplexBoundary ι) :=
  inferInstanceAs (MeasurableSpace {y : ι → ℝ // y ∈ simplexBoundary ι})

/-- The measurable sets of `B` are its Borel sets. -/
instance : BorelSpace (SimplexBoundary ι) :=
  inferInstanceAs (BorelSpace {y : ι → ℝ // y ∈ simplexBoundary ι})

/-- `B` is compact. -/
instance : CompactSpace (SimplexBoundary ι) :=
  isCompact_iff_compactSpace.mp (isCompact_simplexBoundary ι)

/-- `B` is connected when `n ≥ 3`. -/
instance [Fact (3 ≤ Fintype.card ι)] : PreconnectedSpace (SimplexBoundary ι) :=
  Subtype.preconnectedSpace (isPreconnected_simplexBoundary ι Fact.out)

/-- `B` is nonempty when `n ≥ 2`. -/
instance [Nontrivial ι] : Nonempty (SimplexBoundary ι) :=
  (simplexBoundary_nonempty ι).to_subtype

/-- The point of `B` given by a vector of `simplexBoundary ι`. -/
def mk (y : ι → ℝ) (hy : y ∈ simplexBoundary ι) : SimplexBoundary ι :=
  (⟨y, hy⟩ : {y : ι → ℝ // y ∈ simplexBoundary ι})

/-- A point built with `mk` has the given coordinates. -/
@[simp]
theorem coe_mk (y : ι → ℝ) (hy : y ∈ simplexBoundary ι) : ⇑(mk y hy) = y :=
  rfl

/-- The coordinates of a point of `B` form a vector of `B`. -/
theorem coe_mem (y : SimplexBoundary ι) : ⇑y ∈ simplexBoundary ι :=
  (y : {y : ι → ℝ // y ∈ simplexBoundary ι}).2

/-- Points of `B` with the same coordinates are equal. -/
@[ext]
theorem ext {y z : SimplexBoundary ι} (h : ∀ i, y i = z i) : y = z :=
  DFunLike.ext y z h

/-- The coordinates of a point of `B` are nonnegative. -/
theorem nonneg (y : SimplexBoundary ι) (i : ι) : 0 ≤ y i :=
  y.coe_mem.1.1 i

/-- The coordinates of a point of `B` add up to one. -/
theorem sum_eq_one (y : SimplexBoundary ι) : ∑ i, y i = 1 :=
  y.coe_mem.1.2

/-- A point of `B` has a vanishing coordinate. -/
theorem exists_eq_zero (y : SimplexBoundary ι) : ∃ i, y i = 0 :=
  y.coe_mem.2

/-- The coordinates of a point of `B` are at most one. -/
theorem le_one (y : SimplexBoundary ι) (i : ι) : y i ≤ 1 :=
  (Finset.single_le_sum (fun j _ ↦ y.nonneg j) (Finset.mem_univ i)).trans_eq y.sum_eq_one

/-- The coercion `B → (ι → ℝ)` is an isometric embedding. -/
theorem isometry_coe : Isometry fun y : SimplexBoundary ι ↦ (y : ι → ℝ) :=
  isometry_subtype_coe

/-- The coercion `B → (ι → ℝ)` is continuous. -/
theorem continuous_coe : Continuous fun y : SimplexBoundary ι ↦ (y : ι → ℝ) :=
  isometry_coe.continuous

/-- Each coordinate is continuous on `B`. -/
theorem continuous_apply_coe (i : ι) : Continuous fun y : SimplexBoundary ι ↦ y i :=
  (continuous_apply i).comp continuous_coe

/-! ### Vertices -/

section Vertex

variable [DecidableEq ι] [Nontrivial ι]

/-- The vertex `e_i` of `B`. -/
def vertex (i : ι) : SimplexBoundary ι :=
  mk (Pi.single i 1) (single_mem_simplexBoundary i)

/-- The coordinates of a vertex. -/
@[simp]
theorem vertex_apply (i j : ι) : vertex i j = (Pi.single i 1 : ι → ℝ) j :=
  rfl

end Vertex

/-! ### Facets and ridges -/

/-- The facet `F_i = {y ∈ B | y_i = 0}`. -/
def facet (i : ι) : Set (SimplexBoundary ι) :=
  {y | y i = 0}

/-- The relative interior of the facet `F_i`: `y_i = 0` and every other coordinate is
positive. -/
def facetInterior (i : ι) : Set (SimplexBoundary ι) :=
  {y | y i = 0 ∧ ∀ j, j ≠ i → 0 < y j}

/-- The relative interior of the ridge `F_i ∩ F_j` (for `i ≠ j`): `y_i = y_j = 0` and every
other coordinate is positive. -/
def ridgeInterior (i j : ι) : Set (SimplexBoundary ι) :=
  {y | y i = 0 ∧ y j = 0 ∧ ∀ l, l ≠ i → l ≠ j → 0 < y l}

/-- The direction `{u | u_i = 0, ∑ u = 0}` of the affine span of the facet `F_i`. -/
def facetDirection (i : ι) : Submodule ℝ (ι → ℝ) :=
  LinearMap.ker (LinearMap.proj i) ⊓ LinearMap.ker (∑ j, LinearMap.proj j)

/-- Membership in a facet. -/
@[simp]
theorem mem_facet {i : ι} {y : SimplexBoundary ι} : y ∈ facet i ↔ y i = 0 :=
  Iff.rfl

/-- Membership in the relative interior of a facet. -/
@[simp]
theorem mem_facetInterior {i : ι} {y : SimplexBoundary ι} :
    y ∈ facetInterior i ↔ y i = 0 ∧ ∀ j, j ≠ i → 0 < y j :=
  Iff.rfl

/-- Membership in the relative interior of a ridge. -/
@[simp]
theorem mem_ridgeInterior {i j : ι} {y : SimplexBoundary ι} :
    y ∈ ridgeInterior i j ↔ y i = 0 ∧ y j = 0 ∧ ∀ l, l ≠ i → l ≠ j → 0 < y l :=
  Iff.rfl

/-- A vertex lies on every facet except its own. -/
theorem vertex_mem_facet [DecidableEq ι] [Nontrivial ι] {i j : ι} (h : j ≠ i) :
    vertex j ∈ facet i := by
  simp [h.symm]

/-- The facets cover `B`. -/
theorem iUnion_facet : ⋃ i, facet i = (univ : Set (SimplexBoundary ι)) :=
  eq_univ_of_forall fun y ↦ mem_iUnion.2 y.exists_eq_zero

/-- The relative interior of `F_i` lies in `F_i`. -/
theorem facetInterior_subset_facet (i : ι) :
    facetInterior i ⊆ (facet i : Set (SimplexBoundary ι)) :=
  fun _ hy ↦ hy.1

/-- The relative interior of the ridge `F_i ∩ F_j` lies in it. -/
theorem ridgeInterior_subset (i j : ι) :
    ridgeInterior i j ⊆ (facet i ∩ facet j : Set (SimplexBoundary ι)) :=
  fun _ hy ↦ ⟨hy.1, hy.2.1⟩

/-- The relative interior of a ridge does not depend on the order of its two facets. -/
theorem ridgeInterior_comm {i j : ι} {y : SimplexBoundary ι} (hy : y ∈ ridgeInterior i j) :
    y ∈ ridgeInterior j i :=
  ⟨hy.2.1, hy.1, fun l hlj hli ↦ hy.2.2 l hli hlj⟩

/-- A point of the relative interior of `F_i` lies on no other facet. -/
theorem notMem_facet_of_mem_facetInterior {i j : ι} (hji : j ≠ i) {y : SimplexBoundary ι}
    (hy : y ∈ facetInterior i) : y ∉ facet j :=
  fun h ↦ (hy.2 j hji).ne' h

/-- The relative boundary of a facet is the union of its ridges. -/
theorem facet_diff_facetInterior (i : ι) :
    facet i \ facetInterior i =
      ⋃ j ∈ {j | j ≠ i}, (facet i ∩ facet j : Set (SimplexBoundary ι)) := by
  ext y
  constructor
  · rintro ⟨hi, hnot⟩
    simp only [mem_facetInterior, not_and, not_forall, not_lt] at hnot
    obtain ⟨j, hj, hle⟩ := hnot hi
    exact mem_biUnion hj ⟨hi, le_antisymm hle (y.nonneg j)⟩
  · intro hy
    obtain ⟨j, hj, hi, hj0⟩ := mem_iUnion₂.1 hy
    exact ⟨hi, fun h ↦ (h.2 j hj).ne' hj0⟩

/-- The segment from `p` to `y`, parametrised by `ℝ` through `Set.projIcc 0 1`, stays in `B`
when `p` and `y` share a vanishing coordinate. -/
theorem lineMap_projIcc_mem_simplexBoundary {p y : SimplexBoundary ι} {l₀ : ι} (hp : p l₀ = 0)
    (hy : y l₀ = 0) (t : ℝ) :
    AffineMap.lineMap (p : ι → ℝ) y (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) ∈
      simplexBoundary ι := by
  obtain ⟨h0, h1⟩ := (Set.projIcc (0 : ℝ) 1 zero_le_one t).2
  rw [AffineMap.lineMap_apply_module]
  refine ⟨⟨fun l ↦ ?_, ?_⟩, l₀, by simp [hp, hy]⟩
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith [mul_nonneg (sub_nonneg.2 h1) (p.nonneg l), mul_nonneg h0 (y.nonneg l)]
  · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
      ← Finset.mul_sum, p.sum_eq_one, y.sum_eq_one]
    ring

/-- An affine function on `ℝ^ι` that vanishes near a point `p` of `B`, within the face
`{y ∈ B | y_l = 0 for l ∈ Z}` containing `p`, vanishes on the whole face: the segment from `p`
to any point of the face stays in the face, and the function is affine along it. -/
theorem eq_zero_on_face_of_eventually {g : (ι → ℝ) →ᵃ[ℝ] ℝ} {Z : Set ι} (hZ : Z.Nonempty)
    {p : SimplexBoundary ι} (hp : ∀ l ∈ Z, p l = 0)
    (h : ∀ᶠ q : SimplexBoundary ι in 𝓝[{y | ∀ l ∈ Z, y l = 0}] p, g q = 0)
    (y : SimplexBoundary ι) (hy : ∀ l ∈ Z, y l = 0) : g y = 0 := by
  obtain ⟨l₀, hl₀⟩ := hZ
  let q : ℝ → SimplexBoundary ι := fun t ↦
    mk _ (lineMap_projIcc_mem_simplexBoundary (hp l₀ hl₀) (hy l₀ hl₀) t)
  have hq : Continuous q := isometry_coe.isEmbedding.continuous_iff.2 <| by
    change Continuous fun t ↦ AffineMap.lineMap (p : ι → ℝ) (y : ι → ℝ)
      (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ)
    simp only [AffineMap.lineMap_apply_module]
    have : Continuous fun t ↦ (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) :=
      continuous_subtype_val.comp continuous_projIcc
    fun_prop
  have hq0 : q 0 = p := ext fun l ↦ by simp [q]
  have hface (t : ℝ) : q t ∈ {y : SimplexBoundary ι | ∀ l ∈ Z, y l = 0} := fun l hl ↦ by
    simp [q, AffineMap.lineMap_apply_module, hp l hl, hy l hl]
  have hlim : Tendsto q (𝓝 0) (𝓝[{y | ∀ l ∈ Z, y l = 0}] p) :=
    tendsto_nhdsWithin_iff.2 ⟨hq0 ▸ hq.tendsto 0, Eventually.of_forall hface⟩
  obtain ⟨t, ht, ht'⟩ := (((hlim.eventually h).filter_mono nhdsWithin_le_nhds).and
    (Ioo_mem_nhdsGT zero_lt_one)).exists
  have hst : (Set.projIcc (0 : ℝ) 1 zero_le_one t : ℝ) = t := by
    simp [Set.projIcc_of_mem _ ⟨ht'.1.le, ht'.2.le⟩]
  have hgp : g p = 0 := h.self_of_nhdsWithin hp
  simp only [q, coe_mk, hst] at ht
  rw [AffineMap.apply_lineMap, hgp, AffineMap.lineMap_apply_module, smul_zero, zero_add,
    smul_eq_mul] at ht
  exact (mul_eq_zero.1 ht).resolve_left ht'.1.ne'

/-- An affine function on `ℝ^ι` that vanishes near a point of `F_i`, within `F_i`, vanishes on
all of `F_i`. -/
theorem eq_zero_on_facet_of_eventually {g : (ι → ℝ) →ᵃ[ℝ] ℝ} {i : ι} {p : SimplexBoundary ι}
    (hp : p ∈ facet i) (h : ∀ᶠ q : SimplexBoundary ι in 𝓝[facet i] p, g q = 0) :
    ∀ y ∈ facet i, g y = 0 := by
  have hset : {y : SimplexBoundary ι | ∀ l ∈ ({i} : Set ι), y l = 0} = facet i := by
    ext
    simp
  rw [← hset] at h
  exact fun y hy ↦ eq_zero_on_face_of_eventually (singleton_nonempty i) (by simpa using hp) h y
    (by simpa using hy)

/-- An affine function on `ℝ^ι` that vanishes near a point of a ridge, within the ridge, vanishes
on the whole ridge. -/
theorem eq_zero_on_ridge_of_eventually {g : (ι → ℝ) →ᵃ[ℝ] ℝ} {i j : ι} {p : SimplexBoundary ι}
    (hp : p ∈ facet i ∩ facet j)
    (h : ∀ᶠ q : SimplexBoundary ι in 𝓝[facet i ∩ facet j] p, g q = 0) :
    ∀ y ∈ facet i ∩ facet j, g y = 0 := by
  have hset : {y : SimplexBoundary ι | ∀ l ∈ ({i, j} : Set ι), y l = 0} = facet i ∩ facet j := by
    ext
    simp
  rw [← hset] at h
  exact fun y hy ↦ eq_zero_on_face_of_eventually (insert_nonempty i {j}) (by simpa using hp) h y
    (by simpa using hy)

/-- `facetDirection i` is the direction of the affine span of `F_i`. -/
theorem direction_affineSpan_facet (h : 2 ≤ Fintype.card ι) (i : ι) :
    (affineSpan ℝ ((fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' facet i)).direction =
      facetDirection i := by
  classical
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  rw [direction_affineSpan]
  refine le_antisymm ?_ fun u hu ↦ ?_
  · rw [vectorSpan_def, Submodule.span_le]
    rintro _ ⟨_, ⟨y, hy, rfl⟩, _, ⟨z, hz, rfl⟩, rfl⟩
    refine ⟨by simp [mem_facet.1 hy, mem_facet.1 hz], ?_⟩
    simp [Finset.sum_sub_distrib, y.sum_eq_one, z.sum_eq_one]
  obtain ⟨j, hj⟩ := exists_ne i
  have hui : u i = 0 := by simpa using hu.1
  have hsum : ∑ l ∈ Finset.univ.erase i, u l = 0 := by
    rw [Finset.sum_erase _ hui]
    simpa using hu.2
  have hv (l : ι) (hl : l ≠ i) : (Pi.single l 1 : ι → ℝ) - Pi.single j 1 ∈
      vectorSpan ℝ ((fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' facet i) :=
    vsub_mem_vectorSpan ℝ ⟨vertex l, vertex_mem_facet hl, rfl⟩ ⟨vertex j, vertex_mem_facet hj, rfl⟩
  have hu_eq : u = ∑ l ∈ Finset.univ.erase i, u l • ((Pi.single l 1 : ι → ℝ) - Pi.single j 1) := by
    ext m
    simp only [Finset.sum_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, mul_sub,
      Finset.sum_sub_distrib, ← Finset.sum_mul, hsum, zero_mul, sub_zero]
    rw [Finset.sum_erase (f := fun l ↦ u l * (Pi.single l 1 : ι → ℝ) m) _ (by simp [hui])]
    simp [Pi.single_apply]
  rw [hu_eq]
  exact Submodule.sum_mem _ fun l hl ↦ Submodule.smul_mem _ _ (hv l (Finset.ne_of_mem_erase hl))

/-- The facets have dimension `d = n - 2` (`0` if `n ≤ 2`). -/
theorem finrank_facetDirection (i : ι) :
    Module.finrank ℝ (facetDirection i) = Fintype.card ι - 2 := by
  classical
  rcases Nat.lt_or_ge (Fintype.card ι) 2 with h | h
  · have : Subsingleton ι := Fintype.card_le_one_iff_subsingleton.1 (by omega)
    have hbot : facetDirection i = ⊥ := (Submodule.eq_bot_iff _).2 fun u hu ↦
      funext fun l ↦ by rw [Subsingleton.elim l i]; simpa using hu.1
    rw [hbot, finrank_bot]
    omega
  have : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.1 (by omega)
  obtain ⟨j, hj⟩ := exists_ne i
  let Φ : (ι → ℝ) →ₗ[ℝ] ℝ × ℝ := (LinearMap.proj i).prod (∑ l, LinearMap.proj l)
  have hsurj : LinearMap.range Φ = ⊤ := by
    refine LinearMap.range_eq_top.2 fun ⟨a, b⟩ ↦ ⟨Pi.single i a + Pi.single j (b - a), ?_⟩
    simp [Φ, Pi.single_apply, hj.symm, Finset.sum_add_distrib]
  have := LinearMap.finrank_range_add_finrank_ker Φ
  rw [hsurj, LinearMap.ker_prod, finrank_top, Module.finrank_prod, Module.finrank_self,
    Module.finrank_fintype_fun_eq_card] at this
  change 1 + 1 + Module.finrank ℝ (facetDirection i) = Fintype.card ι at this
  omega

/-! ### Coordinate permutations -/

/-- Coordinate permutations act on `B` by `(σ • y) i = y (σ⁻¹ i)`, so that `σ` maps the facet
`F_i` to `F_{σ i}`. -/
instance : MulAction (Equiv.Perm ι) (SimplexBoundary ι) where
  smul σ y := mk (fun i ↦ y (σ⁻¹ i))
    ⟨⟨fun _ ↦ y.nonneg _, (Equiv.sum_comp σ⁻¹ ⇑y).trans y.sum_eq_one⟩, by
      obtain ⟨j, hj⟩ := y.exists_eq_zero
      exact ⟨σ j, by simpa using hj⟩⟩
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The permutation action in coordinates. -/
@[simp]
theorem smul_apply (σ : Equiv.Perm ι) (y : SimplexBoundary ι) (i : ι) :
    (σ • y) i = y (σ⁻¹ i) :=
  rfl

/-- Coordinate permutations are isometries of the sup metric. -/
theorem isometry_perm_smul (σ : Equiv.Perm ι) : Isometry fun y : SimplexBoundary ι ↦ σ • y := by
  intro y z
  rw [← isometry_coe.edist_eq, ← isometry_coe.edist_eq]
  simp_rw [edist_pi_def, Finset.sup_univ_eq_iSup, smul_apply]
  exact Equiv.iSup_comp (g := fun i ↦ edist (y i) (z i)) σ⁻¹

/-- Permutations act on `B` by isometries. -/
instance : IsIsometricSMul (Equiv.Perm ι) (SimplexBoundary ι) :=
  ⟨isometry_perm_smul⟩

/-- Permutations act measurably on `B`. -/
instance : MeasurableConstSMul (Equiv.Perm ι) (SimplexBoundary ι) :=
  ⟨fun σ ↦ (isometry_perm_smul σ).continuous.measurable⟩

/-- The permutation `σ` maps the facet `F_i` onto `F_{σ i}`. -/
theorem smul_mem_facet_iff (σ : Equiv.Perm ι) (y : SimplexBoundary ι) (i : ι) :
    σ • y ∈ facet (σ i) ↔ y ∈ facet i := by
  simp

/-- The preimage of `F_{σ i}` under `σ` is `F_i`. -/
theorem preimage_smul_facet (σ : Equiv.Perm ι) (i : ι) :
    (σ • ·) ⁻¹' facet (σ i) = (facet i : Set (SimplexBoundary ι)) := by
  ext y
  simp

/-- Permutations act on vertices by permuting them. -/
theorem smul_vertex [DecidableEq ι] [Nontrivial ι] (σ : Equiv.Perm ι) (i : ι) :
    σ • vertex i = vertex (σ i) := by
  ext j
  simp [Pi.single_apply, Equiv.symm_apply_eq]

end SimplexBoundary

end Posture
