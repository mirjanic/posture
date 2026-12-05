import Posture.EqualVolume.Basic
import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Walls between the equal-volume cells

Positive cell volumes forbid a cost from lying everywhere above a convex combination of two
others (non-domination, the key step of Lemma 2.6). So distinct costs never agree on a whole
facet. In the relative interior of a facet, the points owned by three or more sites lie on
finitely many affine subspaces of dimension `d - 2 = n - 4`. Near a ridge point with locally
constant owners, the owners are a *fold pair* `α`, `σ_{ij} α`. The three-owner points in the
relative interiors of ridges also lie on finitely many such subspaces. Apart from
non-domination and the volume of a cell on a facet (Lemma 2.5), these facts are not in the
paper.

## Main statements

* `Posture.IsEqualVolume.not_forall_le_wcost`: non-domination, the key step of Lemma 2.6.
* `Posture.IsEqualVolume.exists_mem_facet_wcost_ne`: distinct costs differ on every facet.
* `Posture.measureReal_lagCell_inter_facet`: the volume `ν(B)/(N m_α)` of a cell on each
  facet where its site is maximal, equation (2.15) of Lemma 2.5.
* `Posture.linearIndependent_of_mem_facetInterior`,
  `Posture.exists_affineSubspaces_of_facetInterior`: triple intersections in a facet.
* `Posture.exists_foldPair`: fold pairs on a ridge.
* `Posture.exists_affineSubspaces_of_ridgeInterior`: three-owner points on a ridge.

## Implementation notes

"Dimension `d - 2`" is stated as `Module.finrank ℝ P.direction + 4 ≤ n` for the affine
subspaces `P` of `ℝ^ι`. For `n = 3` this forces there to be no such subspace, as it should when
`d = 1`.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Posture

open SimplexBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-! ### General helpers -/

omit [Fintype ι] [DecidableEq ι] in
/-- Finitely many sets, each confined (when nonempty) to an affine subspace with a property `Pr`,
are together confined to finitely many such subspaces. -/
theorem exists_finset_affineSubspace_cover {T : Type*} [Finite T] {X : T → Set (ι → ℝ)}
    {Pr : AffineSubspace ℝ (ι → ℝ) → Prop}
    (h : ∀ t, (X t).Nonempty → ∃ P, Pr P ∧ X t ⊆ (P : Set (ι → ℝ))) :
    ∃ S : Finset (AffineSubspace ℝ (ι → ℝ)), (∀ P ∈ S, Pr P) ∧
      ∀ t, ∀ x ∈ X t, ∃ P ∈ S, x ∈ P := by
  classical
  have := Fintype.ofFinite T
  choose! P hP using h
  refine ⟨(Finset.univ.filter fun t ↦ (X t).Nonempty).image P, ?_, fun t x hx ↦ ?_⟩
  · simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    rintro _ ⟨t, ht, rfl⟩
    exact (hP t ht).1
  · exact ⟨P t, Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨Finset.mem_univ t, x, hx⟩),
      (hP t ⟨x, hx⟩).2 hx⟩

omit [DecidableEq ι] in
/-- Two points of a facet differ by a vector of its direction. -/
theorem sub_mem_facetDirection {i : ι} {y z : SimplexBoundary ι} (hy : y ∈ facet i)
    (hz : z ∈ facet i) : (y : ι → ℝ) - z ∈ facetDirection i := by
  refine ⟨by simp [mem_facet.1 hy, mem_facet.1 hz], ?_⟩
  simp [Finset.sum_sub_distrib, y.sum_eq_one, z.sum_eq_one]

omit [DecidableEq ι] in
/-- An affine function whose linear part vanishes on the direction of `F_i`, and which vanishes
at a point of `F_i`, vanishes on all of `F_i`. -/
theorem eq_zero_on_facet_of_linear {g : (ι → ℝ) →ᵃ[ℝ] ℝ} {i : ι} {p : SimplexBoundary ι}
    (hp : p ∈ facet i) (hgp : g p = 0) (hlin : ∀ u ∈ facetDirection i, g.linear u = 0) :
    ∀ y ∈ facet i, g y = 0 := by
  intro y hy
  have := g.linear_apply_vsub y p
  rw [vsub_eq_sub, hlin _ (sub_mem_facetDirection hy hp), vsub_eq_sub, hgp, sub_zero] at this
  exact this.symm

omit [Fintype ι] [DecidableEq ι] in
/-- The common zeros, within a set `S` whose differences lie in a subspace `V`, of `m` affine
functions whose linear parts are linearly independent on `V` lie on an affine subspace of
dimension `dim V - m`: through a common zero, with direction the joint kernel of the linear parts
in `V`. -/
theorem exists_affineSubspace_of_linearIndependent_domRestrict [Finite ι]
    {V : Submodule ℝ (ι → ℝ)} {S : Set (ι → ℝ)} (hS : ∀ y ∈ S, ∀ z ∈ S, y - z ∈ V) {m : ℕ}
    {g : Fin m → (ι → ℝ) →ᵃ[ℝ] ℝ} (hind : LinearIndependent ℝ fun a ↦ (g a).linear.domRestrict V) :
    ∃ P : AffineSubspace ℝ (ι → ℝ), Module.finrank ℝ P.direction + m ≤ Module.finrank ℝ V ∧
      ∀ y ∈ S, (∀ a, g a y = 0) → y ∈ P := by
  set Φ := Submodule.span ℝ (Set.range fun a ↦ (g a).linear.domRestrict V)
  have hdim := Subspace.finrank_add_finrank_dualCoannihilator_eq Φ
  rw [finrank_span_eq_card hind, Fintype.card_fin] at hdim
  by_cases hz : ∃ p ∈ S, ∀ a, g a p = 0
  · obtain ⟨p, hp, hgp⟩ := hz
    refine ⟨AffineSubspace.mk' p (Φ.dualCoannihilator.map V.subtype), ?_, fun y hy hgy ↦ ?_⟩
    · rw [AffineSubspace.direction_mk', Submodule.finrank_map_subtype_eq]
      omega
    rw [AffineSubspace.mem_mk', vsub_eq_sub]
    refine ⟨⟨y - p, hS y hy p hp⟩, (Submodule.mem_dualCoannihilator _).2 fun χ hχ ↦ ?_, rfl⟩
    obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).1 hχ
    have hlin (a : Fin m) : (g a).linear (y - p) = 0 := by
      rw [← vsub_eq_sub, (g a).linear_apply_vsub, hgy, hgp, vsub_eq_sub, sub_self]
    simp [hlin]
  · refine ⟨⊥, ?_, fun y hy hgy ↦ absurd ⟨y, hy, hgy⟩ hz⟩
    rw [AffineSubspace.direction_bot, finrank_bot]
    omega

omit [DecidableEq ι] in
/-- Two affine functions whose linear parts, restricted to the direction of `F_i`, are linearly
independent vanish together, within `F_i`, on an affine subspace of dimension `n - 4`. -/
theorem exists_affineSubspace_of_linearIndependent {i : ι} {g g' : (ι → ℝ) →ᵃ[ℝ] ℝ}
    (hind : LinearIndependent ℝ
      ![g.linear.domRestrict (facetDirection i), g'.linear.domRestrict (facetDirection i)]) :
    ∃ P : AffineSubspace ℝ (ι → ℝ), Module.finrank ℝ P.direction + 4 ≤ Fintype.card ι ∧
      ∀ y ∈ facet i, g y = 0 → g' y = 0 → (y : ι → ℝ) ∈ P := by
  have hfun : (fun a : Fin 2 ↦ (![g, g'] a).linear.domRestrict (facetDirection i)) =
      ![g.linear.domRestrict (facetDirection i), g'.linear.domRestrict (facetDirection i)] := by
    ext a : 1
    fin_cases a <;> rfl
  obtain ⟨P, hP, hsub⟩ := exists_affineSubspace_of_linearIndependent_domRestrict
    (S := (fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' facet i)
    (by rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩; exact sub_mem_facetDirection hy hz) (hfun ▸ hind)
  rw [finrank_facetDirection] at hP
  refine ⟨P, by omega, fun y hy hg hg' ↦ hsub _ ⟨y, hy, rfl⟩ fun a ↦ ?_⟩
  fin_cases a
  exacts [hg, hg']

omit [DecidableEq ι] in
/-- An affine function that vanishes somewhere on a ridge but not everywhere on it vanishes, within
the ridge, on an affine subspace of dimension `n - 4`: the ridge spans an affine subspace of
dimension at most `n - 3`, on which the function is nonconstant. -/
theorem exists_affineSubspace_of_ne_on_ridge [Fact (3 ≤ Fintype.card ι)] {i j : ι} (hij : i ≠ j)
    {g : (ι → ℝ) →ᵃ[ℝ] ℝ} (hne : ∃ z ∈ facet i ∩ facet j, g z ≠ 0)
    (hz : ∃ z ∈ facet i ∩ facet j, g z = 0) :
    ∃ P : AffineSubspace ℝ (ι → ℝ), Module.finrank ℝ P.direction + 4 ≤ Fintype.card ι ∧
      ∀ y ∈ facet i ∩ facet j, g y = 0 → (y : ι → ℝ) ∈ P := by
  classical
  set R : Submodule ℝ (ι → ℝ) := facetDirection i ⊓ LinearMap.ker (LinearMap.proj j) with hRdef
  have hR : ∀ y ∈ (fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' (facet i ∩ facet j),
      ∀ z ∈ (fun y : SimplexBoundary ι ↦ (y : ι → ℝ)) '' (facet i ∩ facet j), y - z ∈ R := by
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact ⟨sub_mem_facetDirection hy.1 hz.1, by simp [mem_facet.1 hy.2, mem_facet.1 hz.2]⟩
  obtain ⟨z₁, hz₁, hg₁⟩ := hne
  obtain ⟨z₀, hz₀, hg₀⟩ := hz
  have hind : LinearIndependent ℝ fun _ : Fin 1 ↦ g.linear.domRestrict R := by
    rw [linearIndependent_unique_iff]
    intro h0
    have := LinearMap.congr_fun h0 ⟨_, hR _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₀, hz₀, rfl⟩⟩
    simp only [LinearMap.domRestrict_apply, LinearMap.zero_apply] at this
    rw [← vsub_eq_sub, g.linear_apply_vsub, hg₀, vsub_eq_sub, sub_zero] at this
    exact hg₁ this
  obtain ⟨P, hP, hsub⟩ := exists_affineSubspace_of_linearIndependent_domRestrict hR hind
  have hlt : R < facetDirection i := by
    obtain ⟨l, hli, hlj⟩ := exists_ne_ne Fact.out i j
    refine IsConcreteLE.lt_iff_le_and_exists.2 ⟨inf_le_left,
      (Pi.single j 1 : ι → ℝ) - Pi.single l 1, ⟨by simp [hij, hli.symm], by simp⟩, fun hmem ↦ ?_⟩
    rw [hRdef, Submodule.mem_inf, LinearMap.mem_ker] at hmem
    simp [hlj.symm] at hmem
  have := Submodule.finrank_lt_finrank_of_lt hlt
  rw [finrank_facetDirection] at this
  exact ⟨P, by omega, fun y hy hgy ↦ hsub _ ⟨y, hy, rfl⟩ fun _ ↦ hgy⟩

/-- If the linear parts of two cost differences are dependent on the
direction of `F_i`, a nontrivial combination of the cost differences vanishes on `F_i`: it
vanishes at a common point `p` of the three cells, and its linear part vanishes on the direction
of `F_i`. -/
theorem exists_combo_eq_zero_on_facet {f : Site ι k → ℝ} {α β γ : Site ι k} {i : ι}
    {p : SimplexBoundary ι} (hp : p ∈ facet i) (hpα : p ∈ lagCell f α) (hpβ : p ∈ lagCell f β)
    (hpγ : p ∈ lagCell f γ)
    (hdep : ¬LinearIndependent ℝ ![(β.costLinear - α.costLinear).domRestrict (facetDirection i),
      (γ.costLinear - α.costLinear).domRestrict (facetDirection i)]) :
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ ∀ y ∈ facet i,
      s * (wcost f β y - wcost f α y) + t * (wcost f γ y - wcost f α y) = 0 := by
  rw [LinearIndependent.pair_iff] at hdep
  simp only [not_forall, not_and_or] at hdep
  obtain ⟨s, t, hst, hne⟩ := hdep
  have := eq_zero_on_facet_of_linear hp
    (g := s • (wcostAffine f β - wcostAffine f α) + t • (wcostAffine f γ - wcostAffine f α))
    (by simp [wcost_eq_of_mem_lagCell_inter ⟨hpβ, hpα⟩, wcost_eq_of_mem_lagCell_inter ⟨hpγ, hpα⟩])
    fun u hu ↦ by simpa using LinearMap.congr_fun hst ⟨u, hu⟩
  exact ⟨s, t, hne, fun y hy ↦ by simpa using this y hy⟩

/-- Raising a cost above a convex combination of two others confines its cell to their cells. -/
theorem lagCell_subset_union_of_forall_le {f : Site ι k → ℝ} {α γ δ : Site ι k} {t : ℝ}
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (h : ∀ y, (1 - t) * wcost f γ y + t * wcost f δ y ≤ wcost f α y) :
    lagCell f α ⊆ lagCell f γ ∪ lagCell f δ := by
  intro y hy
  have hγ := mem_lagCell.1 hy γ
  have hδ := mem_lagCell.1 hy δ
  have hy' := h y
  rcases ht₁.lt_or_eq with ht | rfl
  · have : wcost f γ y = wcost f α y := by nlinarith [mul_nonneg ht₀ (sub_nonneg.2 hδ)]
    exact Or.inl (mem_lagCell.2 fun β ↦ this.trans_le (mem_lagCell.1 hy β))
  · have : wcost f δ y = wcost f α y := by linarith
    exact Or.inr (mem_lagCell.2 fun β ↦ this.trans_le (mem_lagCell.1 hy β))

/-- If two weighted costs agree on `F_i`, they differ by a multiple of `y_i`. -/
theorem exists_wcost_sub_wcost_eq_mul_of_eq_on_facet [Nontrivial ι] {v : Site ι k → ℝ}
    {α β : Site ι k} {i : ι} (h : ∀ y ∈ facet i, wcost v α y = wcost v β y) :
    ∃ b : ℝ, ∀ y : SimplexBoundary ι, wcost v β y - wcost v α y = b * y i := by
  obtain ⟨m, hm⟩ := exists_eq_zsmul_ray_of_wcost_eq_on_facet h
  have hcost (y : SimplexBoundary ι) :
      cost β y - cost α y = 2 * Fintype.card ι * (-m) * y i - 2 * (-m) := by
    rw [cost_sub_cost, ← two_mul_sum_ray_mul i (-(m : ℝ)) y.sum_eq_one]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have := congrArg (Int.cast : ℤ → ℝ) (hm j)
    push_cast at this
    rw [show (β j : ℝ) - α j = -m * (ray i j : ℝ) by linarith]
  obtain ⟨l, hl⟩ := exists_ne i
  have hv := h (vertex l) (vertex_mem_facet hl)
  have hc := hcost (vertex l)
  rw [mem_facet.1 (vertex_mem_facet hl), mul_zero, zero_sub] at hc
  refine ⟨2 * Fintype.card ι * (-m), fun y ↦ ?_⟩
  have := hcost y
  simp only [wcost_apply] at hv ⊢
  linarith

/-- Facet rule (ii) as an inclusion: the cell of `α` lies on the facets where `α` is maximal. -/
theorem lagCell_subset_iUnion_facet {f : Site ι k → ℝ} (hf : Site.IsSymmetric f)
    {α : Site ι k} {i : ι} (hi : ∀ j, α j ≤ α i) :
    lagCell f α ⊆ ⋃ j ∈ {j | α j = α i}, facet j := by
  intro y hy
  obtain ⟨j, hj, hmax⟩ := hf.exists_mem_facet_forall_le hy
  exact mem_biUnion (le_antisymm (hi j) (hmax i)) hj

omit [Fintype ι] [DecidableEq ι] in
/-- The transposition of `i` and `j` fixes a point of the relative interior of the ridge. -/
theorem swap_smul_eq_of_mem_ridgeInterior [Fintype ι] [DecidableEq ι] {i j : ι}
    {p : SimplexBoundary ι} (hp : p ∈ ridgeInterior i j) : Equiv.swap i j • p = p := by
  ext l
  by_cases hli : l = i
  · subst hli
    simp [Equiv.swap_inv, hp.1, hp.2.1]
  by_cases hlj : l = j
  · subst hlj
    simp [Equiv.swap_inv, hp.1, hp.2.1]
  · simp [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hli hlj]

/-- For symmetric weights, the transposition of `i` and `j` maps the owners of a point of the
relative interior of the ridge `F_i ∩ F_j` to owners of it. -/
theorem swap_smul_mem_owners_of_mem_ridgeInterior {f : Site ι k → ℝ} (hf : Site.IsSymmetric f)
    {i j : ι} {p : SimplexBoundary ι} (hp : p ∈ ridgeInterior i j) {γ : Site ι k}
    (hγ : γ ∈ owners f p) : Equiv.swap i j • γ ∈ owners f p := by
  have := (hf.smul_mem_owners_smul (Equiv.swap i j) γ p).2 hγ
  rwa [swap_smul_eq_of_mem_ridgeInterior hp] at this

/-- The costs of a fold pair differ by `2 (α_i - α_j)(y_i - y_j)`, a function of the coordinate
transverse to the ridge `F_i ∩ F_j` alone. -/
theorem wcost_sub_wcost_swap {f : Site ι k → ℝ} (hf : Site.IsSymmetric f) (α : Site ι k)
    (i j : ι) (y : SimplexBoundary ι) :
    wcost f α y - wcost f (Equiv.swap i j • α) y = 2 * ((α i : ℝ) - α j) * (y i - y j) := by
  rw [wcost_apply, wcost_apply, hf]
  linarith [cost_swap_sub_cost α i j y]

/-! ### Non-domination and distinct facet costs -/

variable {ν : Measure (SimplexBoundary ι)} [Fact (3 ≤ Fintype.card ι)] [IsFiniteMeasure ν]
  [ν.IsOpenPosMeasure]

/-- The cells of a solution have positive volume. -/
theorem IsEqualVolume.measureReal_lagCell_pos {f : Site ι k → ℝ} (hf : IsEqualVolume ν f)
    (α : Site ι k) : 0 < ν.real (lagCell f α) := by
  rw [hf α]
  exact targetVolume_pos (isOpen_univ.measure_ne_zero ν univ_nonempty)

/-- **Non-domination** (proof of Lemma 2.6). For a solution `f` of the equal-volume problem,
no cost `c^f_α` lies everywhere on `B` above a convex combination of two other costs `c^f_γ`
and `c^f_δ`. -/
theorem IsEqualVolume.not_forall_le_wcost {f : Site ι k → ℝ} (hf : IsEqualVolume ν f)
    {α γ δ : Site ι k} (hγ : α ≠ γ) (hδ : α ≠ δ) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    ¬∀ y, (1 - t) * wcost f γ y + t * wcost f δ y ≤ wcost f α y := by
  intro h
  have hnull : ν (lagCell f α) = 0 := measure_mono_null
    (fun y hy ↦ (lagCell_subset_union_of_forall_le ht₀ ht₁ h hy).imp (⟨hy, ·⟩) (⟨hy, ·⟩))
    (measure_union_null (hf.nullTies hγ) (hf.nullTies hδ))
  exact (hf.measureReal_lagCell_pos α).ne' (by simp [Measure.real, hnull])

/-- **Distinct facet costs**. For a solution `f` of the equal-volume
problem, distinct costs never agree on a whole facet. -/
theorem IsEqualVolume.exists_mem_facet_wcost_ne {f : Site ι k → ℝ} (hf : IsEqualVolume ν f)
    {α β : Site ι k} (hαβ : α ≠ β) (i : ι) : ∃ y ∈ facet i, wcost f α y ≠ wcost f β y := by
  by_contra hcon
  simp only [not_exists, not_and, not_not] at hcon
  obtain ⟨b, hb⟩ := exists_wcost_sub_wcost_eq_mul_of_eq_on_facet hcon
  rcases le_total 0 b with h0 | h0
  · refine hf.not_forall_le_wcost hαβ.symm hαβ.symm le_rfl zero_le_one fun y ↦ ?_
    nlinarith [hb y, y.nonneg i]
  · refine hf.not_forall_le_wcost hαβ hαβ le_rfl zero_le_one fun y ↦ ?_
    nlinarith [hb y, y.nonneg i]

/-- For a solution, a nonzero multiple of the difference of two distinct costs does not vanish on
a whole facet. -/
theorem IsEqualVolume.false_of_mul_sub_eq_zero {f : Site ι k → ℝ} (hf : IsEqualVolume ν f)
    {a b : Site ι k} (hab : a ≠ b) {i : ι} {c : ℝ} (hc : c ≠ 0)
    (h : ∀ y ∈ facet i, c * (wcost f b y - wcost f a y) = 0) : False := by
  obtain ⟨y, hy, hne⟩ := hf.exists_mem_facet_wcost_ne hab i
  exact (mul_eq_zero.1 (h y hy)).elim hc fun h0 ↦ hne (by linarith)

/-- Distinct facet costs survive small perturbations of a solution (a first step towards
`exists_weightedLaplacian_isBigO_cellVolumes`). -/
theorem IsEqualVolume.eventually_exists_mem_facet_wcost_ne {f : Site ι k → ℝ}
    (hf : IsEqualVolume ν f) :
    ∀ᶠ h in 𝓝 (0 : Site ι k → ℝ), ∀ α β : Site ι k, α ≠ β →
      ∀ i, ∃ y ∈ facet i, wcost (f + h) α y ≠ wcost (f + h) β y := by
  have key (α β : Site ι k) (i : ι) : ∀ᶠ h in 𝓝 (0 : Site ι k → ℝ),
      α ≠ β → ∃ y ∈ facet i, wcost (f + h) α y ≠ wcost (f + h) β y := by
    by_cases hαβ : α = β
    · exact Eventually.of_forall fun _ h ↦ absurd hαβ h
    obtain ⟨y, hy, hne⟩ := hf.exists_mem_facet_wcost_ne hαβ i
    have hc : Continuous fun h : Site ι k → ℝ ↦ wcost (f + h) α y - wcost (f + h) β y := by
      simp only [wcost_apply, Pi.add_apply]
      fun_prop
    have h0 : wcost (f + 0) α y - wcost (f + 0) β y ≠ 0 := by simpa [sub_eq_zero] using hne
    filter_upwards [hc.continuousAt.eventually_ne h0] with h hh _
    exact ⟨y, hy, fun heq ↦ hh (by rw [heq, sub_self])⟩
  filter_upwards [eventually_all.2 fun α ↦ eventually_all.2 fun β ↦ eventually_all.2 fun i ↦
    key α β i] with h hh α β hαβ i
  exact hh α β i hαβ

/-- Near a solution, distinct cells meet in null sets (a first step towards
`exists_weightedLaplacian_isBigO_cellVolumes`). -/
theorem IsEqualVolume.eventually_nullTies [FacetHyperplaneNull ν] {f : Site ι k → ℝ}
    (hf : IsEqualVolume ν f) :
    ∀ᶠ h in 𝓝 (0 : Site ι k → ℝ), Laguerre.NullTies ν cost (f + h) :=
  hf.eventually_exists_mem_facet_wcost_ne.mono fun _ hh ↦ nullTies_of_forall_exists_wcost_ne hh

/-! ### Triple intersections -/

variable [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν] [FacetHyperplaneNull ν]

omit [Fact (3 ≤ Fintype.card ι)] [IsFiniteMeasure ν] [ν.IsOpenPosMeasure] [FacetHyperplaneNull ν] in
/-- A permutation fixing `α` and mapping `F_i` to `F_j` shows that the cell of `α` has the same
volume on both facets. -/
theorem measureReal_lagCell_inter_facet_eq_of_eq {f : Site ι k → ℝ} (hf : Site.IsSymmetric f)
    {α : Site ι k} {i j : ι} (h : α i = α j) :
    ν.real (lagCell f α ∩ facet i) = ν.real (lagCell f α ∩ facet j) := by
  have hσα : Equiv.swap i j • α = α := Site.swap_smul_eq_self h
  have hpre : (Equiv.swap i j • ·) ⁻¹' lagCell f α = lagCell f α := by
    ext y
    have := hf.smul_mem_owners_smul (Equiv.swap i j) α y
    rw [mem_owners, mem_owners, hσα] at this
    exact this
  have hfac : (Equiv.swap i j • ·) ⁻¹' facet j = (facet i : Set (SimplexBoundary ι)) := by
    ext y
    simp [Equiv.swap_inv]
  have := SMulInvariantMeasure.measure_preimage_smul (μ := ν) (Equiv.swap i j)
    ((measurableSet_lagCell f α).inter (measurableSet_facet j))
  rw [preimage_inter, hpre, hfac] at this
  simp only [Measure.real, this]

omit [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν] in
/-- The cell of `α` is null on facets where `α` is not maximal. -/
theorem measure_lagCell_inter_facet_eq_zero_of_lt {f : Site ι k → ℝ} (hf : Site.IsSymmetric f)
    {α : Site ι k} {i j : ι} (hi : ∀ l, α l ≤ α i) (hji : α j < α i) :
    ν (lagCell f α ∩ facet j) = 0 := by
  refine measure_mono_null (fun y ⟨hy, hyj⟩ ↦ ?_) ((measure_biUnion_null_iff
    (to_countable {l | α l = α i})).2 fun l hl ↦ measure_facet_inter_facet (i := j) (j := l)
      fun h ↦ hji.ne (by rw [h]; exact hl))
  obtain ⟨l, hl, hyl⟩ := mem_iUnion₂.1 (lagCell_subset_iUnion_facet hf hi hy)
  exact mem_biUnion hl ⟨hyj, hyl⟩

/-- (Lemma 2.5 of the paper.) Over the facets, only those where `α` is maximal carry the cell
of `α`, each the same amount. -/
theorem sum_measureReal_lagCell_inter_facet {α : Site ι k} {i : ι} (hi : ∀ j, α j ≤ α i) :
    ∑ j, ν.real (lagCell (eqVolWeights ν) α ∩ facet j) =
      (Finset.univ.filter fun j ↦ α j = α i).card *
        ν.real (lagCell (eqVolWeights ν) α ∩ facet i) := by
  have hsym := isSymmetric_eqVolWeights (ν := ν) (k := k)
  set g := fun j ↦ ν.real (lagCell (eqVolWeights ν) α ∩ facet j)
  have h1 : ∑ j ∈ Finset.univ.filter (fun j ↦ α j = α i), g j =
      (Finset.univ.filter fun j ↦ α j = α i).card * g i := by
    rw [Finset.sum_congr rfl fun j hj ↦
      measureReal_lagCell_inter_facet_eq_of_eq hsym (Finset.mem_filter.1 hj).2,
      Finset.sum_const, nsmul_eq_mul]
  have h2 : ∑ j ∈ Finset.univ.filter (fun j ↦ ¬α j = α i), g j = 0 :=
    Finset.sum_eq_zero fun j hj ↦ by
      simp only [g, Measure.real, measure_lagCell_inter_facet_eq_zero_of_lt hsym hi
        ((hi j).lt_of_ne (Finset.mem_filter.1 hj).2), ENNReal.toReal_zero]
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j ↦ α j = α i), h1, h2, add_zero]

/-- Lemma 2.5, (2.15): the cell of `α` has volume `ν(B)/(N m_α)` on each facet `F_i` on
which `α_i` is maximal. Here `m_α` is the number of maximal entries of `α`. -/
theorem measureReal_lagCell_inter_facet {α : Site ι k} {i : ι} (hi : ∀ j, α j ≤ α i) :
    ν.real (lagCell (eqVolWeights ν) α ∩ facet i) =
      ν.real univ /
        (Fintype.card (Site ι k) * (Finset.univ.filter fun j ↦ α j = α i).card) := by
  have h := (isEqualVolume_eqVolWeights (ν := ν) α).symm.trans
    ((measureReal_eq_sum_inter_facet (measurableSet_lagCell _ α)).trans
      (sum_measureReal_lagCell_inter_facet hi))
  have hcard : (0 : ℝ) < (Finset.univ.filter fun j ↦ α j = α i).card :=
    Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simp⟩)
  have hN : (0 : ℝ) < Fintype.card (Site ι k) := Nat.cast_pos.2 Fintype.card_pos
  rw [div_eq_iff hN.ne'] at h
  rw [eq_div_iff (mul_pos hN hcard).ne']
  linarith

/-- **Middle cost**. A site owning a point of the relative interior of `F_i`
cannot have, on `F_i`, a cost that is a strict convex combination of the costs of two other
distinct sites: it could only own the null part of `F_i` where those two tie. -/
theorem false_of_convexComb_on_facet {m a b : Site ι k} (hab : a ≠ b) {i : ι}
    {p : SimplexBoundary ι} (hp : p ∈ facetInterior i) (hpm : p ∈ lagCell (eqVolWeights ν) m)
    {μ : ℝ} (hμ₀ : 0 < μ) (hμ₁ : μ < 1)
    (h : ∀ y ∈ facet i, wcost (eqVolWeights ν) m y =
      (1 - μ) * wcost (eqVolWeights ν) a y + μ * wcost (eqVolWeights ν) b y) : False := by
  have hmax := (isSymmetric_eqVolWeights (ν := ν) (k := k)).forall_le_of_mem_facetInterior hpm hp
  have hpos : 0 < ν.real (lagCell (eqVolWeights ν) m ∩ facet i) := by
    rw [measureReal_lagCell_inter_facet hmax]
    have hcard : (0 : ℝ) < (Finset.univ.filter fun j ↦ m j = m i).card :=
      Nat.cast_pos.2 (Finset.card_pos.2 ⟨i, by simp⟩)
    have hN : (0 : ℝ) < Fintype.card (Site ι k) := Nat.cast_pos.2 Fintype.card_pos
    exact div_pos measureReal_univ_pos (mul_pos hN hcard)
  have hsub : lagCell (eqVolWeights ν) m ∩ facet i ⊆
      facet i ∩ {y | wcost (eqVolWeights ν) a y = wcost (eqVolWeights ν) b y} := by
    rintro y ⟨hym, hyi⟩
    refine ⟨hyi, ?_⟩
    have h1 := mem_lagCell.1 hym a
    have h2 := mem_lagCell.1 hym b
    have h3 := h y hyi
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · nlinarith [mul_pos hμ₀ (sub_pos.2 hlt)]
    · nlinarith [mul_pos (sub_pos.2 hμ₁) (sub_pos.2 hgt)]
  have hnull := measure_mono_null hsub (measure_tie_eq_zero (ν := ν)
    ((isEqualVolume_eqVolWeights (ν := ν)).exists_mem_facet_wcost_ne hab i))
  exact hpos.ne' (by simp [Measure.real, hnull])

/-- If the restricted linear parts are dependent, the cost differences are
proportional on `F_i`, with a ratio other than `0` and `1`. -/
theorem exists_ratio_of_not_linearIndependent {α β γ : Site ι k} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hβγ : β ≠ γ) {i : ι} {p : SimplexBoundary ι} (hp : p ∈ facetInterior i)
    (hpα : p ∈ lagCell (eqVolWeights ν) α) (hpβ : p ∈ lagCell (eqVolWeights ν) β)
    (hpγ : p ∈ lagCell (eqVolWeights ν) γ)
    (hdep : ¬LinearIndependent ℝ ![(β.costLinear - α.costLinear).domRestrict (facetDirection i),
      (γ.costLinear - α.costLinear).domRestrict (facetDirection i)]) :
    ∃ r : ℝ, r ≠ 0 ∧ r ≠ 1 ∧ ∀ y ∈ facet i,
      wcost (eqVolWeights ν) γ y - wcost (eqVolWeights ν) α y =
        r * (wcost (eqVolWeights ν) β y - wcost (eqVolWeights ν) α y) := by
  have hf : IsEqualVolume ν (eqVolWeights (k := k) ν) := isEqualVolume_eqVolWeights
  obtain ⟨s, t, hne, hzero⟩ :=
    exists_combo_eq_zero_on_facet (facetInterior_subset_facet i hp) hpα hpβ hpγ hdep
  have ht : t ≠ 0 := fun ht0 ↦ hf.false_of_mul_sub_eq_zero (i := i) hαβ
    (hne.resolve_right (not_not.2 ht0)) fun y hy ↦ by
      have := hzero y hy
      rwa [ht0, zero_mul, add_zero] at this
  refine ⟨-s / t, fun hr ↦ ?_, fun hr ↦ ?_, fun y hy ↦ ?_⟩
  · have hs : s = 0 := neg_eq_zero.1 ((div_eq_zero_iff.1 hr).resolve_right ht)
    refine hf.false_of_mul_sub_eq_zero (i := i) hαγ ht fun y hy ↦ ?_
    have := hzero y hy
    rwa [hs, zero_mul, zero_add] at this
  · rw [div_eq_one_iff_eq ht] at hr
    refine hf.false_of_mul_sub_eq_zero (i := i) hβγ ht fun y hy ↦ ?_
    have := hzero y hy
    rw [show s = -t by linarith] at this
    linarith
  · have := hzero y hy
    field_simp
    linarith

/-- A ratio `r < 0` makes `c_α` the middle cost:
`c_α = (r/(r - 1)) c_β + (1/(1 - r)) c_γ`. -/
theorem false_of_ratio_neg {α β γ : Site ι k} (hβγ : β ≠ γ) {i : ι} {p : SimplexBoundary ι}
    (hp : p ∈ facetInterior i) (hpα : p ∈ lagCell (eqVolWeights ν) α) {r : ℝ} (hr : r < 0)
    (h : ∀ y ∈ facet i, wcost (eqVolWeights ν) γ y - wcost (eqVolWeights ν) α y =
      r * (wcost (eqVolWeights ν) β y - wcost (eqVolWeights ν) α y)) : False := by
  refine false_of_convexComb_on_facet hβγ hp hpα (μ := 1 / (1 - r))
    (by apply div_pos one_pos; linarith) (by rw [div_lt_one (by linarith)]; linarith)
    fun y hy ↦ ?_
  have := h y hy
  have hr' : (1 : ℝ) - r ≠ 0 := by linarith
  field_simp
  linarith

/-- A ratio `r > 1` makes `c_β` the middle cost:
`c_β = (1 - 1/r) c_α + (1/r) c_γ`. -/
theorem false_of_ratio_gt_one {α β γ : Site ι k} (hαγ : α ≠ γ) {i : ι} {p : SimplexBoundary ι}
    (hp : p ∈ facetInterior i) (hpβ : p ∈ lagCell (eqVolWeights ν) β) {r : ℝ} (hr : 1 < r)
    (h : ∀ y ∈ facet i, wcost (eqVolWeights ν) γ y - wcost (eqVolWeights ν) α y =
      r * (wcost (eqVolWeights ν) β y - wcost (eqVolWeights ν) α y)) : False := by
  refine false_of_convexComb_on_facet hαγ hp hpβ (μ := 1 / r) (by positivity)
    (by rw [div_lt_one (by linarith)]; linarith) fun y hy ↦ ?_
  have := h y hy
  have hr' : r ≠ 0 := by linarith
  field_simp
  linarith

/-- Cost differences proportional on `F_i` with a ratio other than `0`
and `1` make one of the three costs a strict convex combination of the other two. -/
theorem false_of_ratio {α β γ : Site ι k} (hαβ : α ≠ β) (hαγ : α ≠ γ) (hβγ : β ≠ γ) {i : ι}
    {p : SimplexBoundary ι} (hp : p ∈ facetInterior i) (hpα : p ∈ lagCell (eqVolWeights ν) α)
    (hpβ : p ∈ lagCell (eqVolWeights ν) β) (hpγ : p ∈ lagCell (eqVolWeights ν) γ) {r : ℝ}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1)
    (h : ∀ y ∈ facet i, wcost (eqVolWeights ν) γ y - wcost (eqVolWeights ν) α y =
      r * (wcost (eqVolWeights ν) β y - wcost (eqVolWeights ν) α y)) : False := by
  rcases lt_or_gt_of_ne hr0 with hneg | hpos
  · exact false_of_ratio_neg hβγ hp hpα hneg h
  rcases lt_or_gt_of_ne hr1 with hlt | hgt
  · exact false_of_convexComb_on_facet hαβ hp hpγ hpos hlt fun y hy ↦ by linarith [h y hy]
  · exact false_of_ratio_gt_one hαγ hp hpβ hgt h

/-- **Triple intersections**, linear-algebra core. If three
distinct sites own a common point in the relative interior of `F_i`, then their cost
differences, restricted to the affine span of `F_i`, have linearly independent linear parts. -/
theorem linearIndependent_of_mem_facetInterior {α β γ : Site ι k} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hβγ : β ≠ γ) {i : ι} {p : SimplexBoundary ι} (hp : p ∈ facetInterior i)
    (hpα : p ∈ lagCell (eqVolWeights ν) α) (hpβ : p ∈ lagCell (eqVolWeights ν) β)
    (hpγ : p ∈ lagCell (eqVolWeights ν) γ) :
    LinearIndependent ℝ ![(β.costLinear - α.costLinear).domRestrict (facetDirection i),
      (γ.costLinear - α.costLinear).domRestrict (facetDirection i)] := by
  by_contra hdep
  obtain ⟨r, hr0, hr1, hr⟩ :=
    exists_ratio_of_not_linearIndependent hαβ hαγ hβγ hp hpα hpβ hpγ hdep
  exact false_of_ratio hαβ hαγ hβγ hp hpα hpβ hpγ hr0 hr1 hr

/-- The points of `F_i` owned by three distinct sites that share a point of
the relative interior of `F_i` lie on one affine subspace of dimension `n - 4`. -/
theorem exists_affineSubspace_triple {α β γ : Site ι k} (hαβ : α ≠ β) (hαγ : α ≠ γ)
    (hβγ : β ≠ γ) {i : ι} {p : SimplexBoundary ι} (hp : p ∈ facetInterior i)
    (hpα : p ∈ lagCell (eqVolWeights ν) α) (hpβ : p ∈ lagCell (eqVolWeights ν) β)
    (hpγ : p ∈ lagCell (eqVolWeights ν) γ) :
    ∃ P : AffineSubspace ℝ (ι → ℝ), Module.finrank ℝ P.direction + 4 ≤ Fintype.card ι ∧
      ∀ y ∈ facet i, y ∈ lagCell (eqVolWeights ν) α → y ∈ lagCell (eqVolWeights ν) β →
        y ∈ lagCell (eqVolWeights ν) γ → (y : ι → ℝ) ∈ P := by
  set f := eqVolWeights (k := k) ν
  obtain ⟨P, hP, hsub⟩ := exists_affineSubspace_of_linearIndependent
    (g := wcostAffine f β - wcostAffine f α) (g' := wcostAffine f γ - wcostAffine f α)
    (by simpa using linearIndependent_of_mem_facetInterior hαβ hαγ hβγ hp hpα hpβ hpγ)
  exact ⟨P, hP, fun y hy hyα hyβ hyγ ↦
    hsub y hy (by simp [wcost_eq_of_mem_lagCell_inter ⟨hyβ, hyα⟩])
      (by simp [wcost_eq_of_mem_lagCell_inter ⟨hyγ, hyα⟩])⟩

/-- **Triple intersections**. In the relative interior of a facet, the
points owned by three or more sites lie on finitely many affine subspaces of dimension
`d - 2 = n - 4` (none if `d = 1`). -/
theorem exists_affineSubspaces_of_facetInterior (i : ι) :
    ∃ S : Finset (AffineSubspace ℝ (ι → ℝ)),
      (∀ P ∈ S, Module.finrank ℝ P.direction + 4 ≤ Fintype.card ι) ∧
      ∀ y ∈ facetInterior i, 3 ≤ (owners (eqVolWeights (k := k) ν) y).card →
        ∃ P ∈ S, (y : ι → ℝ) ∈ P := by
  set f := eqVolWeights (k := k) ν
  obtain ⟨S, hS, hcov⟩ := exists_finset_affineSubspace_cover
    (X := fun t : Site ι k × Site ι k × Site ι k ↦
      {x | ∃ y ∈ facetInterior i, (y : ι → ℝ) = x ∧ t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
        y ∈ lagCell f t.1 ∧ y ∈ lagCell f t.2.1 ∧ y ∈ lagCell f t.2.2})
    (Pr := fun P ↦ Module.finrank ℝ P.direction + 4 ≤ Fintype.card ι)
    fun _ ⟨_, _, hp, rfl, h12, h13, h23, h1, h2, h3⟩ ↦
      (exists_affineSubspace_triple h12 h13 h23 hp h1 h2 h3).imp fun _ ⟨hP, hsub⟩ ↦
        ⟨hP, fun _ ⟨y, hy, hyx, _, _, _, hy1, hy2, hy3⟩ ↦ hyx ▸ hsub y hy.1 hy1 hy2 hy3⟩
  refine ⟨S, hS, fun y hy h3 ↦ ?_⟩
  obtain ⟨α, hα, β, hβ, γ, hγ, hαβ, hαγ, hβγ⟩ := Finset.two_lt_card.1 h3
  exact hcov (α, β, γ) y
    ⟨y, hy, rfl, hαβ, hαγ, hβγ, mem_owners.1 hα, mem_owners.1 hβ, mem_owners.1 hγ⟩

/-! ### Fold pairs -/

section FoldPairs

variable {i j : ι} {p : SimplexBoundary ι}

omit [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν] [FacetHyperplaneNull ν] in
/-- An owner of a point of the relative interior of a ridge `F_i ∩ F_j` has
a zero entry away from `i` and `j`: by the facet rule (i), its entries at `i` and `j` are at least
the others. -/
theorem exists_eq_zero_of_mem_owners_ridge {f : Site ι k → ℝ} (hf : Site.IsSymmetric f)
    (hp : p ∈ ridgeInterior i j) {γ : Site ι k} (hγ : γ ∈ owners f p) :
    ∃ l, l ≠ i ∧ l ≠ j ∧ γ l = 0 := by
  have hle (a l : ι) (ha : p a = 0) (hl : 0 < p l) : γ l ≤ γ a := by
    have := hf.mul_sub_nonpos (mem_owners.1 hγ) a l
    rw [ha] at this
    by_contra hlt
    have : (γ a : ℝ) < γ l := by exact_mod_cast not_le.1 hlt
    nlinarith
  obtain ⟨l₀, hl₀i, hl₀j⟩ := exists_ne_ne Fact.out i j
  obtain ⟨z, hz⟩ := γ.exists_eq_zero
  by_cases hzi : z = i
  · rw [hzi] at hz
    exact ⟨l₀, hl₀i, hl₀j, by have := hle i l₀ hp.1 (hp.2.2 l₀ hl₀i hl₀j); omega⟩
  by_cases hzj : z = j
  · rw [hzj] at hz
    exact ⟨l₀, hl₀i, hl₀j, by have := hle j l₀ hp.2.1 (hp.2.2 l₀ hl₀i hl₀j); omega⟩
  exact ⟨z, hzi, hzj, hz⟩

/-- If the owners of a ridge point are locally constant along the ridge,
two owners agree away from `i` and `j`. -/
theorem apply_eq_of_mem_owners_ridge (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p)
    {γ γ' : Site ι k} (hγ : γ ∈ owners (eqVolWeights ν) p) (hγ' : γ' ∈ owners (eqVolWeights ν) p)
    (l : ι) (hli : l ≠ i) (hlj : l ≠ j) : γ l = γ' l := by
  set f := eqVolWeights (k := k) ν
  have hsym : Site.IsSymmetric f := isSymmetric_eqVolWeights
  have hg := eq_zero_on_ridge_of_eventually (g := wcostAffine f γ - wcostAffine f γ')
    (ridgeInterior_subset i j hp)
    (hloc.mono fun q hq ↦ by
      have h1 : γ ∈ owners f q := by rw [hq]; exact hγ
      have h2 : γ' ∈ owners f q := by rw [hq]; exact hγ'
      simp [wcost_eq_of_mem_lagCell_inter ⟨mem_owners.1 h1, mem_owners.1 h2⟩])
  obtain ⟨κ, hκ⟩ := (exists_const_on_ridge_iff γ γ' i j).1 ⟨f γ' - f γ, fun y hy ↦ by
    have := hg y hy
    simp only [AffineMap.coe_sub, Pi.sub_apply, wcostAffine_apply, wcost_apply] at this
    linarith⟩
  obtain ⟨a, hai, haj, ha⟩ := exists_eq_zero_of_mem_owners_ridge hsym hp hγ
  obtain ⟨b, hbi, hbj, hb⟩ := exists_eq_zero_of_mem_owners_ridge hsym hp hγ'
  have h1 := hκ a hai haj
  have h2 := hκ b hbi hbj
  have h3 := hκ l hli hlj
  rw [ha] at h1
  rw [hb] at h2
  omega

/-- Two owners of a ridge point with locally constant owners are equal if
their `i`-entries are (the latter is automatic if `i = j`). -/
theorem eq_of_mem_owners_ridge (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p)
    {a b : Site ι k} (ha : a ∈ owners (eqVolWeights ν) p) (hb : b ∈ owners (eqVolWeights ν) p)
    (h : i ≠ j → a i = b i) : a = b := by
  have hoff (l : ι) (hlj : l ≠ j) : a l = b l := by
    by_cases hli : l = i
    · rw [hli]; exact h (hli ▸ hlj)
    · exact apply_eq_of_mem_owners_ridge hp hloc ha hb l hli hlj
  ext l
  by_cases hlj : l = j
  · rw [hlj]
    have hsa := a.sum_eq
    have hsb := b.sum_eq
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hsa hsb
    have hsum : ∑ x ∈ Finset.univ.erase j, a x = ∑ x ∈ Finset.univ.erase j, b x :=
      Finset.sum_congr rfl fun l hl ↦ hoff l (Finset.ne_of_mem_erase hl)
    omega
  · exact hoff l hlj

/-- Two owners of a ridge point with locally constant owners have the same
sum of `i`- and `j`-entries. -/
theorem apply_add_apply_eq_of_mem_owners_ridge (hij : i ≠ j) (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p)
    {a b : Site ι k} (ha : a ∈ owners (eqVolWeights ν) p) (hb : b ∈ owners (eqVolWeights ν) p) :
    a i + a j = b i + b j := by
  have hsa := a.sum_eq
  have hsb := b.sum_eq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), ← Finset.add_sum_erase _ _
    (Finset.mem_erase.2 ⟨hij.symm, Finset.mem_univ j⟩)] at hsa hsb
  have hsum : ∑ x ∈ (Finset.univ.erase i).erase j, a x =
      ∑ x ∈ (Finset.univ.erase i).erase j, b x :=
    Finset.sum_congr rfl fun l hl ↦ apply_eq_of_mem_owners_ridge hp hloc ha hb l
      (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl)) (Finset.ne_of_mem_erase hl)
  omega

/-- Owners of a ridge point with locally constant owners have equal
weights: their costs agree at the point. -/
theorem eqVolWeights_eq_of_mem_owners_ridge (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p)
    {a b : Site ι k} (ha : a ∈ owners (eqVolWeights ν) p) (hb : b ∈ owners (eqVolWeights ν) p) :
    eqVolWeights ν a = eqVolWeights ν b := by
  have hw := wcost_eq_of_mem_lagCell_inter ⟨mem_owners.1 ha, mem_owners.1 hb⟩
  have hc : cost a p = cost b p := by
    rw [cost_apply, cost_apply]
    congr 1
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    by_cases hli : l = i
    · rw [hli, hp.1, mul_zero, mul_zero]
    by_cases hlj : l = j
    · rw [hlj, hp.2.1, mul_zero, mul_zero]
    rw [apply_eq_of_mem_owners_ridge hp hloc ha hb l hli hlj]
  rw [wcost_apply, wcost_apply, hc] at hw
  linarith

/-- Three owners of a ridge point with locally constant owners lie on a
line: the middle one is the convex combination of the outer two with weight
`μ = (b_i - a_i)/(c_i - a_i)`. -/
theorem apply_eq_convexComb_of_mem_owners_ridge (hij : i ≠ j) (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p)
    {a b c : Site ι k} (ha : a ∈ owners (eqVolWeights ν) p) (hb : b ∈ owners (eqVolWeights ν) p)
    (hc : c ∈ owners (eqVolWeights ν) p) (hac : a i ≠ c i) (l : ι) :
    (b l : ℝ) = (1 - ((b i : ℝ) - a i) / ((c i : ℝ) - a i)) * a l +
      ((b i : ℝ) - a i) / ((c i : ℝ) - a i) * c l := by
  have hca : (c i : ℝ) - a i ≠ 0 := sub_ne_zero.2 (by exact_mod_cast hac.symm)
  have hsab : (a j : ℝ) = b i + b j - a i := by
    have := congrArg (Nat.cast : ℕ → ℝ) (apply_add_apply_eq_of_mem_owners_ridge hij hp hloc ha hb)
    push_cast at this; linarith
  have hscb : (c j : ℝ) = b i + b j - c i := by
    have := congrArg (Nat.cast : ℕ → ℝ) (apply_add_apply_eq_of_mem_owners_ridge hij hp hloc hc hb)
    push_cast at this; linarith
  by_cases hli : l = i
  · rw [hli]; field_simp; ring
  by_cases hlj : l = j
  · rw [hlj, hsab, hscb]; field_simp; ring
  rw [← apply_eq_of_mem_owners_ridge hp hloc ha hb l hli hlj,
    apply_eq_of_mem_owners_ridge hp hloc hc ha l hli hlj]
  ring

/-- Three owners of a ridge point with locally constant owners cannot have
increasing `i`-entries: the middle one would be a convex combination of the outer two, against
non-domination. -/
theorem false_of_lt_of_lt_owners (hij : i ≠ j) (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p)
    {a b c : Site ι k} (ha : a ∈ owners (eqVolWeights ν) p) (hb : b ∈ owners (eqVolWeights ν) p)
    (hc : c ∈ owners (eqVolWeights ν) p) (hab : a i < b i) (hbc : b i < c i) : False := by
  have hab' : (a i : ℝ) < b i := by exact_mod_cast hab
  have hbc' : (b i : ℝ) < c i := by exact_mod_cast hbc
  have hca : (0 : ℝ) < (c i : ℝ) - a i := by linarith
  refine (isEqualVolume_eqVolWeights (ν := ν)).not_forall_le_wcost (α := b) (γ := a) (δ := c)
    (t := ((b i : ℝ) - a i) / ((c i : ℝ) - a i)) (fun h ↦ hab.ne' (by rw [h]))
    (fun h ↦ hbc.ne (by rw [h])) (div_pos (by linarith) hca).le
    (by rw [div_le_one hca]; linarith) fun y ↦ ?_
  rw [wcost_apply, wcost_apply, wcost_apply, cost_combo (apply_eq_convexComb_of_mem_owners_ridge
    hij hp hloc ha hb hc (hab.trans hbc).ne) y, eqVolWeights_eq_of_mem_owners_ridge hp hloc ha hb,
    eqVolWeights_eq_of_mem_owners_ridge hp hloc hc hb]
  exact le_of_eq (by ring)

/-- A ridge point with locally constant owners has at most two owners. -/
theorem card_owners_le_two (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p) :
    (owners (eqVolWeights (k := k) ν) p).card ≤ 2 := by
  by_contra h3
  obtain ⟨a, ha, b, hb, c, hc, hab, hac, hbc⟩ := Finset.two_lt_card.1 (not_le.1 h3)
  rcases eq_or_ne i j with rfl | hij
  · exact hab (eq_of_mem_owners_ridge hp hloc ha hb fun h ↦ absurd rfl h)
  have hne {x y : Site ι k} (hx : x ∈ owners (eqVolWeights ν) p)
      (hy : y ∈ owners (eqVolWeights ν) p) (hxy : x ≠ y) : x i ≠ y i :=
    fun h ↦ hxy (eq_of_mem_owners_ridge hp hloc hx hy fun _ ↦ h)
  have h1 := hne ha hb hab
  have h2 := hne ha hc hac
  have h3 := hne hb hc hbc
  rcases lt_or_gt_of_ne h1 with h1 | h1 <;> rcases lt_or_gt_of_ne h2 with h2 | h2 <;>
    rcases lt_or_gt_of_ne h3 with h3 | h3 <;>
    first
    | omega
    | exact false_of_lt_of_lt_owners hij hp hloc ha hb hc (by omega) (by omega)
    | exact false_of_lt_of_lt_owners hij hp hloc ha hc hb (by omega) (by omega)
    | exact false_of_lt_of_lt_owners hij hp hloc hb ha hc (by omega) (by omega)
    | exact false_of_lt_of_lt_owners hij hp hloc hb hc ha (by omega) (by omega)
    | exact false_of_lt_of_lt_owners hij hp hloc hc ha hb (by omega) (by omega)
    | exact false_of_lt_of_lt_owners hij hp hloc hc hb ha (by omega) (by omega)

/-- An owner of the ridge point with maximal `i`-entry that is fixed by
`σ_{ij}` is the only owner. -/
theorem owners_eq_singleton_of_swap_smul_eq (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p)
    {α : Site ι k} (hα : α ∈ owners (eqVolWeights ν) p)
    (hmax : ∀ γ ∈ owners (eqVolWeights (k := k) ν) p, γ i ≤ α i)
    (hfix : Equiv.swap i j • α = α) : owners (eqVolWeights ν) p = {α} := by
  refine Finset.eq_singleton_iff_unique_mem.2 ⟨hα, fun γ hγ ↦ ?_⟩
  rcases eq_or_ne i j with rfl | hij
  · exact eq_of_mem_owners_ridge hp hloc hγ hα fun h ↦ absurd rfl h
  refine eq_of_mem_owners_ridge hp hloc hγ hα fun _ ↦ ?_
  have h1 := hmax _ (swap_smul_mem_owners_of_mem_ridgeInterior isSymmetric_eqVolWeights hp hγ)
  rw [Site.swap_smul_apply_left] at h1
  have h2 := congr_arg (· i) hfix
  simp only [Site.swap_smul_apply_left] at h2
  have := hmax γ hγ
  have := apply_add_apply_eq_of_mem_owners_ridge hij hp hloc hγ hα
  omega

/-- The owners of the ridge point are `α` and `σ_{ij} α`, for an owner `α`
with maximal `i`-entry. -/
theorem owners_eq_pair (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p)
    {α : Site ι k} (hα : α ∈ owners (eqVolWeights ν) p)
    (hmax : ∀ γ ∈ owners (eqVolWeights (k := k) ν) p, γ i ≤ α i) :
    owners (eqVolWeights ν) p = {α, Equiv.swap i j • α} := by
  by_cases hfix : Equiv.swap i j • α = α
  · rw [hfix, Finset.pair_eq_singleton]
    exact owners_eq_singleton_of_swap_smul_eq hp hloc hα hmax hfix
  have hsub : {α, Equiv.swap i j • α} ⊆ owners (eqVolWeights ν) p := by
    intro γ hγ
    rw [Finset.mem_insert, Finset.mem_singleton] at hγ
    rcases hγ with rfl | rfl
    exacts [hα, swap_smul_mem_owners_of_mem_ridgeInterior isSymmetric_eqVolWeights hp hα]
  exact (Finset.eq_of_subset_of_card_le hsub (by
    rw [Finset.card_pair (Ne.symm hfix)]; exact card_owners_le_two hp hloc)).symm

/-- Near the ridge point, the owner on the relative interior of `F_i` is the
owner of `p` with the largest `i`-entry. -/
theorem eventually_owners_eq_of_max (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p)
    {α : Site ι k} (hα : α ∈ owners (eqVolWeights ν) p)
    (hmax : ∀ γ ∈ owners (eqVolWeights (k := k) ν) p, γ i ≤ α i) :
    ∀ᶠ q in 𝓝 p, q ∈ facetInterior i → owners (eqVolWeights ν) q = {α} := by
  have hsym := isSymmetric_eqVolWeights (ν := ν) (k := k)
  have hpair := owners_eq_pair hp hloc hα hmax
  have hji : α j ≤ α i := by
    have := hmax (Equiv.swap i j • α) (by rw [hpair]; simp)
    rwa [Site.swap_smul_apply_left] at this
  filter_upwards [eventually_owners_subset (eqVolWeights ν) p] with q hq hqi
  have huniq (γ : Site ι k) (hγ : γ ∈ owners (eqVolWeights ν) q) : γ = α := by
    have hγ' := hq hγ
    rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hγ'
    rcases hγ' with rfl | rfl
    · rfl
    by_contra hne
    have hij : i ≠ j := by rintro rfl; exact hne (Site.swap_smul_eq_self rfl)
    have hlt : (α j : ℝ) < α i := by
      exact_mod_cast lt_of_le_of_ne hji fun h ↦ hne (Site.swap_smul_eq_self h.symm)
    have h1 := mem_lagCell.1 (mem_owners.1 hγ) α
    have h2 := wcost_sub_wcost_swap hsym α i j q
    rw [hqi.1] at h2
    nlinarith [mul_pos (sub_pos.2 hlt) (hqi.2 j hij.symm)]
  obtain ⟨γ, hγ⟩ := owners_nonempty (eqVolWeights ν) q
  exact Finset.eq_singleton_iff_unique_mem.2 ⟨huniq γ hγ ▸ hγ, huniq⟩

omit [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν] [FacetHyperplaneNull ν] in
/-- If all owners of a point have equal costs along a ridge through it, the owners are locally
constant along the ridge. -/
theorem eventually_owners_eq_of_wcost_eq_on_ridge
    (h : ∀ γ ∈ owners (eqVolWeights (k := k) ν) p, ∀ γ' ∈ owners (eqVolWeights (k := k) ν) p,
      ∀ z ∈ facet i ∩ facet j, wcost (eqVolWeights ν) γ z = wcost (eqVolWeights ν) γ' z) :
    ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p := by
  filter_upwards [(eventually_owners_subset (eqVolWeights ν) p).filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with q hq hqr
  refine Finset.Subset.antisymm hq fun γ' hγ' ↦ ?_
  obtain ⟨γ, hγ⟩ := owners_nonempty (eqVolWeights (k := k) ν) q
  exact mem_owners.2 (mem_lagCell.2 fun β ↦
    (h γ' hγ' γ (hq hγ) q hqr).trans_le (mem_lagCell.1 (mem_owners.1 hγ) β))

/-- An owner `α` of the ridge point with maximal `i`-entry: the owners are
`α` and `σ_{ij} α`, and `α_j ≤ α_i`. -/
theorem exists_owner_pair (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p) :
    ∃ α ∈ owners (eqVolWeights (k := k) ν) p,
      (∀ γ ∈ owners (eqVolWeights (k := k) ν) p, γ i ≤ α i) ∧ α j ≤ α i ∧
        owners (eqVolWeights ν) p = {α, Equiv.swap i j • α} := by
  obtain ⟨α, hα, hmax⟩ := Finset.exists_max_image _ (fun γ : Site ι k ↦ γ i)
    (owners_nonempty (eqVolWeights (k := k) ν) p)
  have hpair := owners_eq_pair hp hloc hα hmax
  have hσ : Equiv.swap i j • α ∈ owners (eqVolWeights ν) p := by
    rw [hpair]
    simp
  exact ⟨α, hα, hmax, by simpa using hmax _ hσ, hpair⟩

/-- **Fold pairs**. Let `p` lie in the relative interior of a ridge
`F_i ∩ F_j`, with its set of owners locally constant along the ridge. Then its owners are a site
`α` and its transpose `σ_{ij} α`, which may coincide. Near `p`, the owner in the relative
interior of `F_i` is `α`, and the owner in that of `F_j` is `σ_{ij} α`. -/
theorem exists_foldPair (hp : p ∈ ridgeInterior i j)
    (hloc : ∀ᶠ q in 𝓝[facet i ∩ facet j] p,
      owners (eqVolWeights (k := k) ν) q = owners (eqVolWeights ν) p) :
    ∃ α : Site ι k, α j ≤ α i ∧ owners (eqVolWeights ν) p = {α, Equiv.swap i j • α} ∧
      (∀ᶠ q in 𝓝 p, q ∈ facetInterior i → owners (eqVolWeights ν) q = {α}) ∧
      ∀ᶠ q in 𝓝 p, q ∈ facetInterior j →
        owners (eqVolWeights ν) q = {Equiv.swap i j • α} := by
  obtain ⟨α, hα, hmax, hαji, hpair⟩ := exists_owner_pair hp hloc
  refine ⟨α, hαji, hpair, eventually_owners_eq_of_max hp hloc hα hmax,
    eventually_owners_eq_of_max (ridgeInterior_comm hp) (by rwa [inter_comm])
      (by rw [hpair]; simp) fun γ hγ ↦ ?_⟩
  rw [hpair, Finset.mem_insert, Finset.mem_singleton] at hγ
  rcases hγ with rfl | rfl
  · simpa using hαji
  · exact le_rfl

omit [IsFiniteMeasure ν] [ν.IsOpenPosMeasure]
  [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν] [FacetHyperplaneNull ν] in
/-- The points of a ridge owned by two sites whose costs differ somewhere
on the ridge, and that share a point of its relative interior, lie on one affine subspace of
dimension `n - 4`. -/
theorem exists_affineSubspace_pair (hij : i ≠ j) {γ γ' : Site ι k} (hp : p ∈ ridgeInterior i j)
    (hpγ : p ∈ lagCell (eqVolWeights ν) γ) (hpγ' : p ∈ lagCell (eqVolWeights ν) γ')
    (hne : ∃ z ∈ facet i ∩ facet j, wcost (eqVolWeights ν) γ z ≠ wcost (eqVolWeights ν) γ' z) :
    ∃ P : AffineSubspace ℝ (ι → ℝ), Module.finrank ℝ P.direction + 4 ≤ Fintype.card ι ∧
      ∀ y ∈ facet i ∩ facet j, y ∈ lagCell (eqVolWeights ν) γ →
        y ∈ lagCell (eqVolWeights ν) γ' → (y : ι → ℝ) ∈ P := by
  set f := eqVolWeights (k := k) ν
  obtain ⟨z, hz, hzne⟩ := hne
  obtain ⟨P, hP, hsub⟩ := exists_affineSubspace_of_ne_on_ridge hij
    (g := wcostAffine f γ - wcostAffine f γ') ⟨z, hz, by simpa [sub_eq_zero] using hzne⟩
    ⟨p, ridgeInterior_subset i j hp, by simp [wcost_eq_of_mem_lagCell_inter ⟨hpγ, hpγ'⟩]⟩
  exact ⟨P, hP, fun y hy hyγ hyγ' ↦
    hsub y hy (by simp [wcost_eq_of_mem_lagCell_inter ⟨hyγ, hyγ'⟩])⟩

/-- A ridge point with three or more owners has two owners whose costs
differ somewhere on the ridge: otherwise its owners are locally constant along the ridge, and
there are at most two (`card_owners_le_two`). -/
theorem exists_owners_wcost_ne_of_three_le (hp : p ∈ ridgeInterior i j)
    (h3 : 3 ≤ (owners (eqVolWeights (k := k) ν) p).card) :
    ∃ γ ∈ owners (eqVolWeights (k := k) ν) p, ∃ γ' ∈ owners (eqVolWeights (k := k) ν) p,
      ∃ z ∈ facet i ∩ facet j, wcost (eqVolWeights ν) γ z ≠ wcost (eqVolWeights ν) γ' z := by
  by_contra hdiff
  simp only [not_exists, not_and, not_not] at hdiff
  have h2 := card_owners_le_two hp (eventually_owners_eq_of_wcost_eq_on_ridge hdiff)
  omega

/-- **Three-owner points on ridges**. In the relative
interior of a ridge `F_i ∩ F_j`, the points owned by three or more sites lie on finitely many
affine subspaces of dimension `d - 2 = n - 4`. If two owners of such a point have costs differing
on the ridge, it lies on their tie plane; otherwise its owners are locally constant along the
ridge, and `exists_foldPair` allows only two. -/
theorem exists_affineSubspaces_of_ridgeInterior (i j : ι) :
    ∃ S : Finset (AffineSubspace ℝ (ι → ℝ)),
      (∀ P ∈ S, Module.finrank ℝ P.direction + 4 ≤ Fintype.card ι) ∧
      ∀ y ∈ ridgeInterior i j, 3 ≤ (owners (eqVolWeights (k := k) ν) y).card →
        ∃ P ∈ S, (y : ι → ℝ) ∈ P := by
  rcases eq_or_ne i j with rfl | hij
  · obtain ⟨S, hS, hcov⟩ := exists_affineSubspaces_of_facetInterior (ν := ν) (k := k) i
    exact ⟨S, hS, fun y hy h3 ↦ hcov y ⟨hy.1, fun l hl ↦ hy.2.2 l hl hl⟩ h3⟩
  set f := eqVolWeights (k := k) ν
  obtain ⟨S, hS, hcov⟩ := exists_finset_affineSubspace_cover
    (X := fun t : Site ι k × Site ι k ↦ {x | ∃ y ∈ ridgeInterior i j, (y : ι → ℝ) = x ∧
      y ∈ lagCell f t.1 ∧ y ∈ lagCell f t.2 ∧
        ∃ z ∈ facet i ∩ facet j, wcost f t.1 z ≠ wcost f t.2 z})
    (Pr := fun P ↦ Module.finrank ℝ P.direction + 4 ≤ Fintype.card ι)
    fun _ ⟨_, _, hp, rfl, h1, h2, hne⟩ ↦ (exists_affineSubspace_pair hij hp h1 h2 hne).imp
      fun _ ⟨hP, hsub⟩ ↦ ⟨hP, fun _ ⟨y, hy, hyx, hy1, hy2, _⟩ ↦
        hyx ▸ hsub y (ridgeInterior_subset i j hy) hy1 hy2⟩
  refine ⟨S, hS, fun y hy h3 ↦ ?_⟩
  obtain ⟨γ, hγ, γ', hγ', z, hz, hne⟩ := exists_owners_wcost_ne_of_three_le hy h3
  exact hcov (γ, γ') y ⟨y, hy, rfl, mem_owners.1 hγ, mem_owners.1 hγ', z, hz, hne⟩

end FoldPairs

end Posture
