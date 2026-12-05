import Posture.Laguerre.Basic
import Posture.Simplex.Boundary
import Posture.Simplex.Sites

/-!
# Costs and Laguerre cells on the simplex boundary

The site `α` has the cost `c_α(y) = 2 α·y` on `B`. With weights `v`, the weighted cost is
`c^v_α = 2 α·y + v_α`, and the closed Laguerre cell `𝕃^v_α ⊆ B` is where `c^v_α` is minimal
(equations (2.3) and (2.4) of the paper). A point is *owned* by the sites whose cells contain it.

Two costs can agree on a whole facet. This happens exactly when the sites differ by an integer
multiple of `r_i = n e_i - 𝟏`. In every such tie, the lower site omits the `i`-th
variable.

## Main definitions

* `Posture.Site.costLinear α`: the cost `y ↦ 2 α·y` as a linear functional on `ℝ^ι`.
* `Posture.cost α`, `Posture.wcost v α`: the cost and the weighted cost on `B`.
* `Posture.wcostAffine v α`: the weighted cost as an affine function on `ℝ^ι`.
* `Posture.lagCell v α`: the closed Laguerre cell `𝕃^v_α`.
* `Posture.owners v y`: the sites owning `y`.
* `Posture.ray i`: the integer vector `r_i = n e_i - 𝟏`.

## Main statements

* `Posture.cost_smul`, `Posture.lagCell_smul`: equivariance under permutations.
* `Posture.cost_swap_sub_cost`, `Posture.cost_combo`: the cost is linear in the site.
* `Posture.exists_const_on_facet_iff_eq_smul_ray`, `Posture.two_mul_sum_ray_mul`:
  linear forms that are constant on a facet.
* `Posture.exists_const_on_facet_iff`: costs that differ by a constant on a facet.
* `Posture.apply_eq_zero_of_eq_add_ray`: the lower site of a tie omits the variable.
-/

open Set Filter
open scoped Topology

namespace Posture

open SimplexBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

namespace Site

/-- The cost `y ↦ 2 α·y` of the site `α`, as a linear functional on `ℝ^ι`. -/
def costLinear (α : Site ι k) : (ι → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i, (2 * (α i : ℝ)) • LinearMap.proj i

/-- The cost functional in coordinates. -/
theorem costLinear_apply (α : Site ι k) (y : ι → ℝ) :
    α.costLinear y = 2 * ∑ i, (α i : ℝ) * y i := by
  simp [costLinear, Finset.mul_sum, mul_assoc]

end Site

/-- The cost `c_α(y) = 2 α·y` of the site `α` at the point `y` of `B`. -/
def cost (α : Site ι k) (y : SimplexBoundary ι) : ℝ :=
  α.costLinear y

/-- The weighted cost `c^v_α(y) = 2 α·y + v_α` (equation (2.3) of the paper). -/
def wcost (v : Site ι k → ℝ) (α : Site ι k) (y : SimplexBoundary ι) : ℝ :=
  cost α y + v α

/-- The weighted cost as an affine function on `ℝ^ι`. -/
def wcostAffine (v : Site ι k → ℝ) (α : Site ι k) : (ι → ℝ) →ᵃ[ℝ] ℝ :=
  α.costLinear.toAffineMap + AffineMap.const ℝ (ι → ℝ) (v α)

/-- The closed Laguerre cell `𝕃^v_α ⊆ B` of the site `α` for the weights `v` (equation (2.4) of the
paper): the points where `c^v_α` is minimal among all sites. -/
def lagCell (v : Site ι k → ℝ) (α : Site ι k) : Set (SimplexBoundary ι) :=
  Laguerre.cell cost v α

/-- The sites owning the point `y`, i.e. those whose cells contain `y`. -/
noncomputable def owners (v : Site ι k → ℝ) (y : SimplexBoundary ι) : Finset (Site ι k) := by
  classical
  exact Finset.univ.filter fun α ↦ y ∈ lagCell v α

/-- The cost in coordinates: `c_α(y) = 2 α·y`. -/
theorem cost_apply (α : Site ι k) (y : SimplexBoundary ι) :
    cost α y = 2 * ∑ i, (α i : ℝ) * y i :=
  α.costLinear_apply y

/-- The weighted cost, unfolded. -/
theorem wcost_apply (v : Site ι k → ℝ) (α : Site ι k) (y : SimplexBoundary ι) :
    wcost v α y = cost α y + v α :=
  rfl

/-- The affine weighted cost agrees with the weighted cost on `B`. -/
@[simp]
theorem wcostAffine_apply (v : Site ι k → ℝ) (α : Site ι k) (y : SimplexBoundary ι) :
    wcostAffine v α y = wcost v α y :=
  rfl

/-- The linear part of the affine weighted cost is the cost functional. -/
@[simp]
theorem linear_wcostAffine (v : Site ι k → ℝ) (α : Site ι k) :
    (wcostAffine v α).linear = α.costLinear := by
  ext y
  simp [wcostAffine]

/-- Membership in a Laguerre cell, unfolded. -/
theorem mem_lagCell {v : Site ι k → ℝ} {α : Site ι k} {y : SimplexBoundary ι} :
    y ∈ lagCell v α ↔ ∀ β, wcost v α y ≤ wcost v β y :=
  Iff.rfl

/-- A site owns `y` exactly when its cell contains `y`. -/
@[simp]
theorem mem_owners {v : Site ι k → ℝ} {y : SimplexBoundary ι} {α : Site ι k} :
    α ∈ owners v y ↔ y ∈ lagCell v α := by
  simp [owners]

/-- The costs are nonnegative on `B`. -/
theorem cost_nonneg (α : Site ι k) (y : SimplexBoundary ι) : 0 ≤ cost α y := by
  rw [cost_apply]
  exact mul_nonneg zero_le_two
    (Finset.sum_nonneg fun i _ ↦ mul_nonneg (Nat.cast_nonneg _) (y.nonneg i))

/-- The costs are at most `2k` on `B`. -/
theorem cost_le (α : Site ι k) (y : SimplexBoundary ι) : cost α y ≤ 2 * k := by
  rw [cost_apply]
  have h : ∑ i, (α i : ℝ) * y i ≤ ∑ i, (α i : ℝ) :=
    Finset.sum_le_sum fun i _ ↦ mul_le_of_le_one_right (Nat.cast_nonneg _) (y.le_one i)
  have hk : ∑ i, (α i : ℝ) = k := by exact_mod_cast α.sum_eq
  linarith

/-- The costs are continuous on `B`. -/
theorem continuous_cost (α : Site ι k) : Continuous (cost α) := by
  have : cost α = fun y ↦ 2 * ∑ i, (α i : ℝ) * y i := funext (cost_apply α)
  rw [this]
  exact continuous_const.mul
    (continuous_finsetSum _ fun i _ ↦ continuous_const.mul (continuous_apply_coe i))

/-- The Laguerre cells are closed. -/
theorem isClosed_lagCell (v : Site ι k → ℝ) (α : Site ι k) : IsClosed (lagCell v α) :=
  Laguerre.isClosed_cell continuous_cost α

/-- The Laguerre cells are measurable. -/
theorem measurableSet_lagCell (v : Site ι k → ℝ) (α : Site ι k) :
    MeasurableSet (lagCell v α) :=
  (isClosed_lagCell v α).measurableSet

/-- The cells cover `B`. -/
theorem iUnion_lagCell [Nontrivial ι] (v : Site ι k → ℝ) : ⋃ α, lagCell v α = univ :=
  Laguerre.iUnion_cell

/-- The cell volumes of the costs `c_α` are the volumes of the Laguerre cells. -/
@[simp]
theorem cellVolumes_cost {ν : MeasureTheory.Measure (SimplexBoundary ι)} (v : Site ι k → ℝ)
    (α : Site ι k) : Laguerre.cellVolumes ν cost v α = ν.real (lagCell v α) :=
  rfl

/-- Adding a constant to the weights does not move the cells. -/
theorem lagCell_add_const (v : Site ι k → ℝ) (t : ℝ) (α : Site ι k) :
    lagCell (fun β ↦ v β + t) α = lagCell v α :=
  Laguerre.cell_add_const t α

/-- A point owned by two sites is a tie between their weighted costs. -/
theorem wcost_eq_of_mem_lagCell_inter {v : Site ι k → ℝ} {α β : Site ι k}
    {y : SimplexBoundary ι} (h : y ∈ lagCell v α ∩ lagCell v β) : wcost v α y = wcost v β y :=
  Laguerre.add_eq_add_of_mem_cell_inter h

/-- Every point has an owner. -/
theorem owners_nonempty [Nontrivial ι] (v : Site ι k → ℝ) (y : SimplexBoundary ι) :
    (owners v y).Nonempty := by
  obtain ⟨α, hα⟩ := mem_iUnion.1 ((iUnion_lagCell v).symm ▸ mem_univ y)
  exact ⟨α, mem_owners.2 hα⟩

/-- Near `y`, every owner of a point already owns `y`. -/
theorem eventually_owners_subset (v : Site ι k → ℝ) (y : SimplexBoundary ι) :
    ∀ᶠ q in 𝓝 y, owners v q ⊆ owners v y := by
  have h (α : Site ι k) : ∀ᶠ q in 𝓝 y, α ∉ owners v y → q ∉ lagCell v α := by
    by_cases hα : α ∈ owners v y
    · exact Eventually.of_forall fun _ h ↦ absurd hα h
    · filter_upwards [Laguerre.eventually_notMem_cell continuous_cost
        (mt mem_owners.2 hα)] with q hq _ using hq
  filter_upwards [eventually_all.2 h] with q hq α hα
  by_contra hy
  exact hq α hy (mem_owners.1 hα)

/-- The cost difference of two sites. -/
theorem cost_sub_cost (α β : Site ι k) (y : SimplexBoundary ι) :
    cost α y - cost β y = 2 * ∑ i, ((α i : ℝ) - β i) * y i := by
  simp only [cost_apply, ← mul_sub, ← Finset.sum_sub_distrib, sub_mul]

/-- The cost is linear in the site vector: if `β = s α + t γ` entrywise, then
`c_β = s c_α + t c_γ`. -/
theorem cost_combo {α β γ : Site ι k} {s t : ℝ} (h : ∀ i, (β i : ℝ) = s * α i + t * γ i)
    (y : SimplexBoundary ι) : cost β y = s * cost α y + t * cost γ y := by
  simp only [cost_apply, h, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
  ring

/-- Exchanging two entries of a site changes its cost by `-2 (α_i - α_j)(y_i - y_j)`. -/
theorem cost_swap_sub_cost (α : Site ι k) (i j : ι) (y : SimplexBoundary ι) :
    cost (Equiv.swap i j • α) y - cost α y = -2 * ((α i : ℝ) - α j) * (y i - y j) := by
  rcases eq_or_ne i j with rfl | hij
  · rw [Site.swap_smul_eq_self rfl]; ring
  rw [cost_sub_cost, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase _ _ (show j ∈ Finset.univ.erase i by simp [hij.symm]),
    Finset.sum_eq_zero fun l hl ↦ ?_, Site.swap_smul_apply_left, Site.swap_smul_apply_right]
  · ring
  · simp only [Finset.mem_erase] at hl
    rw [Site.swap_smul_apply_of_ne α hl.2.1 hl.1, sub_self, zero_mul]

/-- The cost of a pure power `k e_i` is `2k y_i`. -/
theorem cost_eq_of_apply_eq {α : Site ι k} {i : ι} (h : α i = k) (y : SimplexBoundary ι) :
    cost α y = 2 * k * y i := by
  rw [cost_apply, Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun j _ hj ↦ by
    simp [Site.apply_eq_zero_of_apply_eq h hj], h]
  ring

/-- A site with a positive entry at `l` costs at least `2 y_l`. -/
theorem two_mul_le_cost {α : Site ι k} {l : ι} (hl : 1 ≤ α l) (y : SimplexBoundary ι) :
    2 * y l ≤ cost α y := by
  rw [cost_apply]
  have hle : (α l : ℝ) * y l ≤ ∑ m, (α m : ℝ) * y m :=
    Finset.single_le_sum (fun m _ ↦ mul_nonneg (Nat.cast_nonneg _) (y.nonneg m))
      (Finset.mem_univ l)
  have : y l ≤ (α l : ℝ) * y l := le_mul_of_one_le_left (y.nonneg l) (by exact_mod_cast hl)
  linarith

/-- The cost of a site at the vertex `e_j` is `2 α_j`. -/
theorem cost_vertex [Nontrivial ι] (α : Site ι k) (j : ι) : cost α (vertex j) = 2 * α j := by
  simp [cost_apply, Pi.single_apply]

/-! ### Equivariance -/

/-- Permuting both the site and the point preserves the cost. -/
theorem cost_smul (σ : Equiv.Perm ι) (α : Site ι k) (y : SimplexBoundary ι) :
    cost (σ • α) (σ • y) = cost α y := by
  simp only [cost_apply, Site.smul_apply, SimplexBoundary.smul_apply]
  congr 1
  exact Equiv.sum_comp σ⁻¹ fun i ↦ (α i : ℝ) * y i

/-- For symmetric weights, permuting the site and the point preserves the weighted cost. -/
theorem Site.IsSymmetric.wcost_smul {v : Site ι k → ℝ} (hv : Site.IsSymmetric v)
    (σ : Equiv.Perm ι) (α : Site ι k) (y : SimplexBoundary ι) :
    wcost v (σ • α) (σ • y) = wcost v α y := by
  rw [wcost_apply, wcost_apply, cost_smul, hv]

/-- Permuting the weights permutes the cells: the cell of `σ • α` for the weights
`β ↦ v (σ⁻¹ • β)` is the image under `σ` of the cell of `α` for `v`. -/
theorem lagCell_smul (σ : Equiv.Perm ι) (v : Site ι k → ℝ) (α : Site ι k) :
    lagCell (fun β ↦ v (σ⁻¹ • β)) (σ • α) = (σ • ·) '' lagCell v α := by
  ext y
  have hc (γ : Site ι k) : cost (σ • γ) y = cost γ (σ⁻¹ • y) := by
    rw [← cost_smul σ γ (σ⁻¹ • y), smul_inv_smul]
  rw [Set.image_smul, Set.mem_smul_set_iff_inv_smul_mem, mem_lagCell, mem_lagCell]
  refine ⟨fun h β ↦ ?_, fun h β ↦ ?_⟩
  · simpa only [wcost_apply, hc, inv_smul_smul] using h (σ • β)
  · have h1 := hc (σ⁻¹ • β)
    rw [smul_inv_smul] at h1
    simpa only [wcost_apply, hc α, h1, inv_smul_smul] using h (σ⁻¹ • β)

/-- For symmetric weights, `σ` maps the cell of `α` onto the cell of `σ • α`. -/
theorem Site.IsSymmetric.lagCell_smul {v : Site ι k → ℝ} (hv : Site.IsSymmetric v)
    (σ : Equiv.Perm ι) (α : Site ι k) : lagCell v (σ • α) = (σ • ·) '' lagCell v α := by
  have hv' : (fun β ↦ v (σ⁻¹ • β)) = v := funext fun β ↦ hv σ⁻¹ β
  calc lagCell v (σ • α) = lagCell (fun β ↦ v (σ⁻¹ • β)) (σ • α) := by rw [hv']
    _ = _ := Posture.lagCell_smul σ v α

/-- For symmetric weights, `σ • α` owns `σ • y` exactly when `α` owns `y`. -/
theorem Site.IsSymmetric.smul_mem_owners_smul {v : Site ι k → ℝ} (hv : Site.IsSymmetric v)
    (σ : Equiv.Perm ι) (α : Site ι k) (y : SimplexBoundary ι) :
    σ • α ∈ owners v (σ • y) ↔ α ∈ owners v y := by
  rw [mem_owners, mem_owners, hv.lagCell_smul]
  exact (MulAction.injective σ).mem_set_image

/-! ### Ties on a facet -/

/-- The integer vector `r_i = n e_i - 𝟏`, where `n = |ι|`. -/
def ray (i : ι) : ι → ℤ :=
  fun j ↦ (if j = i then (Fintype.card ι : ℤ) else 0) - 1

/-- On `V = {∑ y = 1}`, `2 (b r_i)·y = 2 n b y_i - 2 b`. -/
theorem two_mul_sum_ray_mul (i : ι) (b : ℝ) {y : ι → ℝ} (hy : ∑ j, y j = 1) :
    2 * ∑ j, b * (ray i j : ℝ) * y j = 2 * Fintype.card ι * b * y i - 2 * b := by
  have h (j : ι) : b * (ray i j : ℝ) * y j =
      (if j = i then b * Fintype.card ι * y i else 0) - b * y j := by
    by_cases hj : j = i
    · subst hj; simp [ray]; ring
    · simp [ray, hj]
  simp only [h, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    ← Finset.mul_sum, hy]
  ring

/-- For `u` with `∑ u = 0`, the function `y ↦ u·y` is constant on
the facet `F_i` exactly when `u` is a real multiple of `r_i`. -/
theorem exists_const_on_facet_iff_eq_smul_ray [Nontrivial ι] {u : ι → ℝ} (hu : ∑ j, u j = 0)
    (i : ι) :
    (∃ C : ℝ, ∀ y ∈ facet i, ∑ j, u j * y j = C) ↔ ∃ b : ℝ, ∀ j, u j = b * ray i j := by
  refine ⟨fun ⟨C, hC⟩ ↦ ⟨-C, fun j ↦ ?_⟩, fun ⟨b, hb⟩ ↦ ⟨-b, fun y hy ↦ ?_⟩⟩
  · have hoff (l : ι) (hl : l ≠ i) : u l = C := by
      simpa [Pi.single_apply] using hC (vertex l) (vertex_mem_facet hl)
    rcases eq_or_ne j i with rfl | hj
    · have h1 := Finset.add_sum_erase Finset.univ u (Finset.mem_univ j)
      rw [hu, Finset.sum_congr rfl fun l hl ↦ hoff l (Finset.ne_of_mem_erase hl),
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ,
        nsmul_eq_mul, Nat.cast_sub Fintype.card_pos, Nat.cast_one] at h1
      simp only [ray, ↓reduceIte, Int.cast_sub, Int.cast_natCast, Int.cast_one]
      linarith
    · simp [ray, hj, hoff j hj]
  · have := two_mul_sum_ray_mul i b y.sum_eq_one
    rw [mem_facet.1 hy, mul_zero, zero_sub] at this
    simp only [hb]
    linarith

/-- The costs of two sites differ by a constant on the facet `F_i` exactly when
the sites differ by an integer multiple of `r_i`. -/
theorem exists_const_on_facet_iff [Nontrivial ι] (α β : Site ι k) (i : ι) :
    (∃ C : ℝ, ∀ y ∈ facet i, cost α y - cost β y = C) ↔
      ∃ m : ℤ, ∀ j, (α j : ℤ) - β j = m * ray i j := by
  have hα : ∑ j, (α j : ℝ) = k := by exact_mod_cast α.sum_eq
  have hβ : ∑ j, (β j : ℝ) = k := by exact_mod_cast β.sum_eq
  have hu : ∑ j, 2 * ((α j : ℝ) - β j) = 0 := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, hα, hβ, sub_self, mul_zero]
  have hcost (y : SimplexBoundary ι) :
      cost α y - cost β y = ∑ j, 2 * ((α j : ℝ) - β j) * y j := by
    rw [cost_sub_cost, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ (mul_assoc _ _ _).symm
  simp only [hcost]
  rw [exists_const_on_facet_iff_eq_smul_ray hu]
  refine ⟨fun ⟨b, hb⟩ ↦ ?_, fun ⟨m, hm⟩ ↦ ⟨2 * m, fun j ↦ ?_⟩⟩
  · obtain ⟨j, hj⟩ := exists_ne i
    have hbj : b = 2 * ((β j : ℝ) - α j) := by have := hb j; simp [ray, hj] at this; linarith
    refine ⟨(β j : ℤ) - α j, fun l ↦ ?_⟩
    have hl := hb l
    rw [hbj] at hl
    have : ((α l : ℝ) - β l) = ((β j : ℝ) - α j) * (ray i l : ℝ) := by linarith
    exact_mod_cast this
  · have : ((α j : ℝ) - β j) = m * (ray i j : ℝ) := by exact_mod_cast hm j
    rw [this]
    ring

/-- With weights: if two weighted costs agree on `F_i`, the sites differ by an
integer multiple of `r_i`. -/
theorem exists_eq_zsmul_ray_of_wcost_eq_on_facet [Nontrivial ι] {v : Site ι k → ℝ}
    {α β : Site ι k} {i : ι} (h : ∀ y ∈ facet i, wcost v α y = wcost v β y) :
    ∃ m : ℤ, ∀ j, (α j : ℤ) - β j = m * ray i j :=
  (exists_const_on_facet_iff α β i).1
    ⟨v β - v α, fun y hy ↦ by have := h y hy; simp only [wcost_apply] at this; linarith⟩

/-- If both `α` and `α + m r_i` with `m ≥ 1` are allowed sites, then the zero of
`α` sits at `i`. -/
theorem apply_eq_zero_of_eq_add_ray {α β : Site ι k} {i : ι} {m : ℤ} (hm : 0 < m)
    (h : ∀ j, (β j : ℤ) = α j + m * ray i j) : α i = 0 := by
  obtain ⟨l, hl⟩ := α.exists_eq_zero
  by_contra hi
  have hli : l ≠ i := fun h' ↦ hi (h' ▸ hl)
  have := h l
  simp [ray, hli, hl] at this
  omega

/-- If two weighted costs agree on the facet `F_i`, the sites are equal or one of them omits the
`i`-th variable. -/
theorem eq_or_apply_eq_zero_of_wcost_eq_on_facet [Nontrivial ι] {v : Site ι k → ℝ}
    {α β : Site ι k} {i : ι} (h : ∀ y ∈ facet i, wcost v α y = wcost v β y) :
    α = β ∨ α i = 0 ∨ β i = 0 := by
  obtain ⟨m, hm⟩ := exists_eq_zsmul_ray_of_wcost_eq_on_facet h
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · refine Or.inr (Or.inl (apply_eq_zero_of_eq_add_ray (α := α) (β := β) (neg_pos.2 hneg) ?_))
    intro j
    linarith [hm j]
  · left
    ext j
    have := hm j
    simp only [zero_mul, sub_eq_zero, Nat.cast_inj] at this
    exact this
  · refine Or.inr (Or.inr (apply_eq_zero_of_eq_add_ray (α := β) (β := α) hpos ?_))
    intro j
    linarith [hm j]

/-- On a ridge: the costs of two sites differ by a constant on the ridge
`F_i ∩ F_j` exactly when the differences of their entries agree away from `i` and `j`. -/
theorem exists_const_on_ridge_iff [Fact (3 ≤ Fintype.card ι)] (α β : Site ι k) (i j : ι) :
    (∃ C : ℝ, ∀ y ∈ facet i ∩ facet j, cost α y - cost β y = C) ↔
      ∃ κ : ℤ, ∀ l, l ≠ i → l ≠ j → (α l : ℤ) - β l = κ := by
  have hv (l : ι) (hi : l ≠ i) (hj : l ≠ j) : vertex l ∈ facet i ∩ facet j :=
    ⟨vertex_mem_facet hi, vertex_mem_facet hj⟩
  refine ⟨fun ⟨C, hC⟩ ↦ ?_, fun ⟨κ, hκ⟩ ↦ ⟨2 * κ, fun y hy ↦ ?_⟩⟩
  · obtain ⟨l₀, hl₀i, hl₀j⟩ := exists_ne_ne Fact.out i j
    refine ⟨(α l₀ : ℤ) - β l₀, fun l hi hj ↦ ?_⟩
    have h1 := hC _ (hv l hi hj)
    have h2 := hC _ (hv l₀ hl₀i hl₀j)
    rw [cost_vertex, cost_vertex] at h1 h2
    have : ((α l : ℝ) - β l) = (α l₀ : ℝ) - β l₀ := by linarith
    exact_mod_cast this
  rw [cost_sub_cost, Finset.sum_congr rfl fun l _ ↦ ?_, ← Finset.mul_sum, y.sum_eq_one, mul_one]
  by_cases hi : l = i
  · simp [hi, mem_facet.1 hy.1]
  by_cases hj : l = j
  · simp [hj, mem_facet.1 hy.2]
  rw [show ((α l : ℝ) - β l) = κ by exact_mod_cast hκ l hi hj]

end Posture
