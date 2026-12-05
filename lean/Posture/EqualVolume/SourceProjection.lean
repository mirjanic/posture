import Posture.EqualVolume.Basic
import Posture.Laguerre.SourceExpansion
import Posture.Simplex.FacetMeasure

/-!
# The simplex source projection

The projection moves a point of `F_i` in the direction `n e_i - 1` until another
coordinate first vanishes. These algebraic statements use the original degree-`k`
monomial sites and impose no permutation invariance on the weights or measure.

The separate measure-theoretic obligation is that this piecewise affine projection
multiplies facet measure by `n - 1`.
-/

open Set MeasureTheory

namespace Posture.SourceProjection

open SimplexBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

/-- Moving in the real direction of the facet ray. -/
def step (i : ι) (s : ℝ) (y : SimplexBoundary ι) : ι → ℝ :=
  fun l ↦ y l + s * (ray i l : ℝ)

/-- The facet ray preserves the coordinate sum. -/
theorem sum_ray (i : ι) : ∑ l, (ray i l : ℝ) = 0 := by
  simp [ray, Finset.sum_sub_distrib]

/-- Source motion stays in the affine span of the simplex. -/
theorem sum_step (i : ι) (s : ℝ) (y : SimplexBoundary ι) : ∑ l, step i s y l = 1 := by
  simp [step, Finset.sum_add_distrib, ← Finset.mul_sum, sum_ray, y.sum_eq_one]

/-- The site pairing with a facet ray. -/
theorem sum_site_mul_ray (α : Site ι k) (i : ι) :
    ∑ l, (α l : ℝ) * (ray i l : ℝ) = (Fintype.card ι : ℝ) * α i - k := by
  have hsum : ∑ l, (α l : ℝ) = k := by exact_mod_cast α.sum_eq
  simpa [ray, mul_sub, mul_ite, Finset.sum_sub_distrib, hsum] using
    (mul_comm (α i : ℝ) (Fintype.card ι : ℝ))

/-- A branch ends on the source boundary when the least remaining coordinate vanishes. -/
theorem step_mem_boundary {i j : ι} {y : SimplexBoundary ι} (hy : y ∈ facet i)
    (hji : j ≠ i) (hmin : ∀ l, l ≠ i → y j ≤ y l) :
    step i (y j) y ∈ simplexBoundary ι := by
  refine ⟨⟨fun l ↦ ?_, sum_step i (y j) y⟩, j, ?_⟩
  · by_cases hl : l = i
    · subst l
      have hn : (1 : ℝ) ≤ Fintype.card ι := by
        exact_mod_cast (Fintype.card_pos_iff.2 (show Nonempty ι from ⟨i⟩))
      simpa [step, ray, mem_facet.1 hy] using mul_nonneg (y.nonneg j) (sub_nonneg.2 hn)
    · simpa [step, ray, hl] using sub_nonneg.2 (hmin l hl)
  · simp [step, ray, hji]

/-- The endpoint of the branch where coordinate `j` is least. -/
def point {i j : ι} (y : SimplexBoundary ι) (hy : y ∈ facet i) (hji : j ≠ i)
    (hmin : ∀ l, l ≠ i → y j ≤ y l) : SimplexBoundary ι :=
  SimplexBoundary.mk (step i (y j) y) (step_mem_boundary hy hji hmin)

/-- Branch coordinates agree with the source motion formula. -/
@[simp]
theorem point_apply {i j : ι} (y : SimplexBoundary ι) (hy : y ∈ facet i) (hji : j ≠ i)
    (hmin : ∀ l, l ≠ i → y j ≤ y l) (l : ι) :
    point y hy hji hmin l = y l + y j * (ray i l : ℝ) := rfl

/-- Cost differences increase along a branch by the exposed coordinate difference. -/
theorem wcost_sub_step {v : Site ι k → ℝ} {i j : ι} {y : SimplexBoundary ι}
    (hy : y ∈ facet i) (hji : j ≠ i) (hmin : ∀ l, l ≠ i → y j ≤ y l)
    (α γ : Site ι k) :
    wcost v γ (point y hy hji hmin) - wcost v α (point y hy hji hmin) =
      wcost v γ y - wcost v α y +
        2 * Fintype.card ι * ((γ i : ℝ) - α i) * y j := by
  have hmove (δ : Site ι k) : cost δ (point y hy hji hmin) =
      cost δ y + 2 * y j * ((Fintype.card ι : ℝ) * δ i - k) := by
    calc
      cost δ (point y hy hji hmin) =
          2 * ∑ l, ((δ l : ℝ) * y l + y j * ((δ l : ℝ) * (ray i l : ℝ))) := by
        rw [cost_apply]
        congr 1
        exact Finset.sum_congr rfl fun l _ ↦ by rw [point_apply]; ring
      _ = cost δ y + 2 * y j * ((Fintype.card ι : ℝ) * δ i - k) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_site_mul_ray, cost_apply]
        ring
  simp only [wcost_apply, hmove]
  ring

/-- Off the finitely many tie hyperplanes of sites vanishing at `i`, projection gives a
strictly unique owner. This is a pointwise assertion, with arbitrary weights. -/
theorem strict_owner_point {v : Site ι k → ℝ} {α : Site ι k} {i j : ι}
    {y : SimplexBoundary ι} (hy : y ∈ facetInterior i) (hji : j ≠ i)
    (hmin : ∀ l, l ≠ i → y j ≤ y l) (hα : α i = 0) (hcell : y ∈ lagCell v α)
    (hstrict : ∀ γ : Site ι k, γ ≠ α → γ i = 0 → wcost v α y < wcost v γ y) :
    ∀ γ : Site ι k, γ ≠ α →
      wcost v α (point y hy.1 hji hmin) < wcost v γ (point y hy.1 hji hmin) := by
  intro γ hγα
  have hmove := wcost_sub_step (v := v) hy.1 hji hmin α γ
  simp only [hα, Nat.cast_zero, sub_zero] at hmove
  by_cases hγ : γ i = 0
  · have h := hstrict γ hγα hγ
    simp only [hγ, Nat.cast_zero, mul_zero, zero_mul, add_zero] at hmove
    linarith
  · have hn : (0 : ℝ) < Fintype.card ι := by
      exact_mod_cast (Fintype.card_pos_iff.2 (show Nonempty ι from ⟨i⟩))
    have hγpos : (0 : ℝ) < γ i := by exact_mod_cast Nat.pos_of_ne_zero hγ
    have hinc : 0 < 2 * (Fintype.card ι : ℝ) * (γ i : ℝ) * y j :=
      mul_pos (mul_pos (mul_pos zero_lt_two hn) hγpos) (hy.2 j hji)
    have hle : wcost v α y ≤ wcost v γ y := hcell γ
    linarith

/-- Two distinct sites both vanishing at `i` cannot have identical prices on `F_i`. -/
theorem exists_wcost_ne_of_apply_eq_zero [Nontrivial ι] {v : Site ι k → ℝ}
    {α γ : Site ι k} {i : ι} (hγα : γ ≠ α) (hα : α i = 0) (hγ : γ i = 0) :
    ∃ y ∈ facet i, wcost v γ y ≠ wcost v α y := by
  by_contra h
  simp only [not_exists, not_and, not_not] at h
  obtain ⟨m, hm⟩ := exists_eq_zsmul_ray_of_wcost_eq_on_facet h
  have hn : (1 : ℤ) < Fintype.card ι := by exact_mod_cast (Fintype.one_lt_card : 1 < Fintype.card ι)
  have hmi := hm i
  simp only [hγ, hα, Nat.cast_zero, sub_self, ray] at hmi
  have hm0 : m = 0 := (mul_eq_zero.1 hmi.symm).resolve_right (by omega)
  apply hγα
  ext l
  have hl := hm l
  simp only [hm0, zero_mul, sub_eq_zero, Nat.cast_inj] at hl
  exact hl

/-- A facet-parallel difference, valid at every source point. -/
theorem cost_sub_of_eq_add_ray {α β : Site ι k} {i : ι} {m : ℤ}
    (h : ∀ l, (β l : ℤ) = α l + m * ray i l) (y : SimplexBoundary ι) :
    cost β y - cost α y = 2 * Fintype.card ι * (m : ℝ) * y i - 2 * m := by
  rw [cost_sub_cost, ← two_mul_sum_ray_mul i (m : ℝ) y.sum_eq_one]
  congr 1
  apply Finset.sum_congr rfl
  intro l _
  have hl : (β l : ℝ) = α l + (m : ℝ) * (ray i l : ℝ) := by exact_mod_cast h l
  rw [hl]
  ring

/-- Price equality on a whole facet makes one site globally dominated. -/
theorem wcost_sub_of_facet_tie [Nontrivial ι] {v : Site ι k → ℝ} {α β : Site ι k}
    {i : ι} {m : ℤ} (h : ∀ l, (β l : ℤ) = α l + m * ray i l)
    (htie : ∀ y ∈ facet i, wcost v β y = wcost v α y) (y : SimplexBoundary ι) :
    wcost v β y - wcost v α y = 2 * Fintype.card ι * (m : ℝ) * y i := by
  obtain ⟨j, hji⟩ := exists_ne i
  have hx := vertex_mem_facet (ι := ι) hji
  have ht := htie (vertex j) hx
  have hc := cost_sub_of_eq_add_ray h (vertex j)
  rw [mem_facet.1 hx, mul_zero, zero_sub] at hc
  simp only [wcost_apply] at ht ⊢
  have hc' := cost_sub_of_eq_add_ray h y
  linarith

/-- At a positive parallel tie, the dominated site's entire closed cell is trapped in the
facet and also belongs to its partner. -/
theorem cell_subset_of_facet_tie [Nontrivial ι] {v : Site ι k → ℝ} {α β : Site ι k}
    {i : ι} {m : ℤ} (hm : 0 < m) (h : ∀ l, (β l : ℤ) = α l + m * ray i l)
    (htie : ∀ y ∈ facet i, wcost v β y = wcost v α y) :
    lagCell v β ⊆ facet i ∩ lagCell v α := by
  intro y hy
  have hp := wcost_sub_of_facet_tie h htie y
  have hn : (0 : ℝ) < Fintype.card ι := by
    exact_mod_cast (Fintype.card_pos_iff.2 (show Nonempty ι from ⟨i⟩))
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hc : 0 < 2 * (Fintype.card ι : ℝ) * (m : ℝ) :=
    mul_pos (mul_pos zero_lt_two hn) hm'
  have hle : wcost v β y ≤ wcost v α y := hy α
  have hyi : y i = 0 := by
    by_contra hne
    have hpos := mul_pos hc (lt_of_le_of_ne (y.nonneg i) (Ne.symm hne))
    linarith
  simp only [hyi, mul_zero] at hp
  refine ⟨hyi, fun γ ↦ ?_⟩
  have hγ : wcost v β y ≤ wcost v γ y := hy γ
  change wcost v α y ≤ wcost v γ y
  linarith

omit [DecidableEq ι] in
/-- A least coordinate away from `i` always exists. -/
theorem exists_min_other [Nontrivial ι] (i : ι) (y : SimplexBoundary ι) :
    ∃ j, j ≠ i ∧ ∀ l, l ≠ i → y j ≤ y l := by
  have : Nonempty {j : ι // j ≠ i} := by
    obtain ⟨j, hj⟩ := exists_ne i
    exact ⟨⟨j, hj⟩⟩
  obtain ⟨j, hj⟩ := Finite.exists_min (fun j : {j : ι // j ≠ i} ↦ y j)
  exact ⟨j, j.2, fun l hl ↦ hj ⟨l, hl⟩⟩

/-- A deterministic choice of branch for the projection. -/
noncomputable def least [Nontrivial ι] (i : ι) (y : SimplexBoundary ι) : ι :=
  (exists_min_other i y).choose

omit [DecidableEq ι] in
theorem least_ne [Nontrivial ι] (i : ι) (y : SimplexBoundary ι) : least i y ≠ i :=
  (exists_min_other i y).choose_spec.1

omit [DecidableEq ι] in
theorem least_le [Nontrivial ι] (i : ι) (y : SimplexBoundary ι) :
    ∀ l, l ≠ i → y (least i y) ≤ y l :=
  (exists_min_other i y).choose_spec.2

/-- The source projection on `F_i`, extended by the identity elsewhere. -/
noncomputable def project [Nontrivial ι] (i : ι) (y : SimplexBoundary ι) : SimplexBoundary ι := by
  classical
  exact if hy : y ∈ facet i then point y hy (least_ne i y) (least_le i y) else y

/-- On its source facet the map has the branch formula. -/
theorem project_eq_point [Nontrivial ι] {i : ι} {y : SimplexBoundary ι} (hy : y ∈ facet i) :
    project i y = point y hy (least_ne i y) (least_le i y) := by
  simp [project, hy]

section Measure

variable [Fact (3 ≤ Fintype.card ι)] [Nontrivial ι]
variable {ν : Measure (SimplexBoundary ι)} [FacetHyperplaneNull ν]

omit [DecidableEq ι] [Nontrivial ι] in
/-- Almost every point on a source facet lies in its relative interior. -/
theorem ae_mem_facetInterior (i : ι) :
    ∀ᵐ y ∂ν, y ∈ facet i → y ∈ facetInterior i := by
  rw [ae_iff]
  convert (measure_facet_diff_facetInterior (ν := ν) i) using 1
  congr 1
  ext y
  simp

omit [Fact (3 ≤ Fintype.card ι)] in
/-- The only rivals whose cost increments can vanish tie with the partner on a null set. -/
theorem ae_wcost_ne_of_apply_eq_zero {v : Site ι k → ℝ} {α γ : Site ι k} {i : ι}
    (hγα : γ ≠ α) (hα : α i = 0) (hγ : γ i = 0) :
    ∀ᵐ y ∂ν, y ∈ facet i → wcost v γ y ≠ wcost v α y := by
  rw [ae_iff]
  convert (measure_tie_eq_zero (ν := ν)
    (exists_wcost_ne_of_apply_eq_zero (v := v) hγα hα hγ)) using 1
  congr 1
  ext y
  simp

/-- At a facet tie, almost every point of the dominated cell projects to unique ownership. -/
theorem ae_project_unique_of_facet_tie {v : Site ι k → ℝ} {α β : Site ι k}
    {i : ι} {m : ℤ} (hm : 0 < m) (h : ∀ l, (β l : ℤ) = α l + m * ray i l)
    (htie : ∀ y ∈ facet i, wcost v β y = wcost v α y) :
    ∀ᵐ y ∂ν, y ∈ lagCell v β → project i y ∈ Laguerre.uniqueCell cost v α := by
  have hα := apply_eq_zero_of_eq_add_ray hm h
  have htrap := cell_subset_of_facet_tie hm h htie
  have hzero (γ : Site ι k) : ∀ᵐ y ∂ν,
      γ ≠ α → γ i = 0 → y ∈ facet i → wcost v γ y ≠ wcost v α y := by
    by_cases hγα : γ = α
    · exact Filter.Eventually.of_forall fun _ hne ↦ False.elim (hne hγα)
    by_cases hγ : γ i = 0
    · filter_upwards [ae_wcost_ne_of_apply_eq_zero (ν := ν) (v := v) hγα hα hγ] with y hy
      exact fun _ _ ↦ hy
    · exact Filter.Eventually.of_forall fun _ _ heq ↦ False.elim (hγ heq)
  have hall : ∀ᵐ y ∂ν, ∀ γ : Site ι k,
      γ ≠ α → γ i = 0 → y ∈ facet i → wcost v γ y ≠ wcost v α y :=
    Filter.eventually_all.2 hzero
  filter_upwards [ae_mem_facetInterior (ν := ν) i, hall] with y hyint hyzero hy
  obtain ⟨hyi, hya⟩ := htrap hy
  rw [project_eq_point hyi]
  apply strict_owner_point (hyint hyi) (least_ne i y) (least_le i y) hα hya
  intro γ hγα hγ
  have hle : wcost v α y ≤ wcost v γ y := hya γ
  exact lt_of_le_of_ne hle (Ne.symm (hyzero γ hγα hγ hyi))

/-- A Borel carrier obtained by deleting the facet boundary and the exceptional cost ties. -/
def carrier (v : Site ι k → ℝ) (α β : Site ι k) (i : ι) : Set (SimplexBoundary ι) :=
  lagCell v β ∩ facetInterior i ∩
    ⋂ γ : Site ι k, {y | γ ≠ α → γ i = 0 → wcost v α y < wcost v γ y}

omit [Fact (3 ≤ Fintype.card ι)] [Nontrivial ι] in
theorem measurableSet_carrier (v : Site ι k → ℝ) (α β : Site ι k) (i : ι) :
    MeasurableSet (carrier v α β i) := by
  have hfi : MeasurableSet (facetInterior i : Set (SimplexBoundary ι)) := by
    have heq : facetInterior i = facet i ∩ ⋂ l : {l : ι // l ≠ i}, {y | 0 < y l} := by
      ext y
      simp [facetInterior]
    rw [heq]
    exact (measurableSet_facet i).inter (MeasurableSet.iInter fun l ↦
      (isOpen_lt (f := fun _ : SimplexBoundary ι ↦ (0 : ℝ))
        continuous_const (continuous_apply_coe (l : ι))).measurableSet)
  refine ((measurableSet_lagCell v β).inter hfi).inter (MeasurableSet.iInter fun γ ↦ ?_)
  by_cases hγα : γ = α
  · simp [hγα]
  by_cases hγ : γ i = 0
  · simpa [hγα, hγ, wcost] using
      (isOpen_lt ((continuous_cost α).add
        (continuous_const : Continuous fun _ : SimplexBoundary ι ↦ v α))
        ((continuous_cost γ).add
        (continuous_const : Continuous fun _ : SimplexBoundary ι ↦ v γ))).measurableSet
  · simp [hγ]

/-- The carrier loses no volume from the trapped cell. -/
theorem carrier_ae_cell_of_facet_tie {v : Site ι k → ℝ} {α β : Site ι k}
    {i : ι} {m : ℤ} (hm : 0 < m) (h : ∀ l, (β l : ℤ) = α l + m * ray i l)
    (htie : ∀ y ∈ facet i, wcost v β y = wcost v α y) :
    carrier v α β i =ᵐ[ν] lagCell v β := by
  have hproj := ae_project_unique_of_facet_tie (ν := ν) hm h htie
  filter_upwards [ae_mem_facetInterior (ν := ν) i, hproj] with y hyint hyproj
  apply propext
  refine ⟨fun hy ↦ hy.1.1, fun hy ↦ ?_⟩
  have hyi := (cell_subset_of_facet_tie hm h htie hy).1
  have hfi := hyint hyi
  refine ⟨⟨hy, hfi⟩, mem_iInter.2 fun γ ↦ ?_⟩
  intro hγα hγ
  have hp : wcost v α (project i y) < wcost v γ (project i y) := hyproj hy γ hγα
  have hmove := wcost_sub_step (v := v) hyi (least_ne i y) (least_le i y) α γ
  have hα := apply_eq_zero_of_eq_add_ray hm h
  rw [← project_eq_point hyi] at hmove
  simp only [hα, hγ, Nat.cast_zero, sub_self, mul_zero, zero_mul, add_zero] at hmove
  linarith

omit [Fact (3 ≤ Fintype.card ι)] in
/-- The projection of the carrier lies entirely in the partner's unique-owner region. -/
theorem project_carrier_subset_unique {v : Site ι k → ℝ} {α β : Site ι k}
    {i : ι} {m : ℤ} (hm : 0 < m) (h : ∀ l, (β l : ℤ) = α l + m * ray i l)
    (htie : ∀ y ∈ facet i, wcost v β y = wcost v α y) :
    project i '' carrier v α β i ⊆ Laguerre.uniqueCell cost v α := by
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨⟨hycell, hyfi⟩, hystrict⟩ := hy
  rw [project_eq_point hyfi.1]
  apply strict_owner_point hyfi (least_ne i y) (least_le i y)
    (apply_eq_zero_of_eq_add_ray hm h) (cell_subset_of_facet_tie hm h htie hycell).2
  exact fun γ hγα hγ ↦ (mem_iInter.1 hystrict γ) hγα hγ

/-- The concrete simplex algebra and null hyperplanes supply the geometric expansion
certificate once the source measure's projection inequality is known. -/
theorem hasSourceExpansion_of_facet_tie {v : Site ι k → ℝ} {α β : Site ι k}
    {i : ι} {m : ℤ} {γ : ℝ} (hm : 0 < m)
    (h : ∀ l, (β l : ℤ) = α l + m * ray i l)
    (htie : ∀ y ∈ facet i, wcost v β y = wcost v α y)
    (hexpand : ∀ E : Set (SimplexBoundary ι), MeasurableSet E → E ⊆ facet i →
      γ * ν.real E ≤ ν.real (project i '' E)) :
    Laguerre.HasSourceExpansion ν cost v β α γ := by
  refine ⟨carrier v α β i, project i, carrier_ae_cell_of_facet_tie hm h htie,
    project_carrier_subset_unique hm h htie, ?_⟩
  exact hexpand _ (measurableSet_carrier v α β i) fun _ hy ↦ hy.1.2.1

variable [IsFiniteMeasure ν]

/-- No optimizer has a facet-parallel equality if every facet projection expands by a
factor greater than one. The source measure need not be invariant under any group. -/
theorem nullTies_of_isMaxOn_of_facetExpansion {v : Site ι k → ℝ} {γ : ℝ}
    (hν : ν univ ≠ 0) (hγ : 1 < γ)
    (hexpand : ∀ (i : ι) (E : Set (SimplexBoundary ι)), MeasurableSet E → E ⊆ facet i →
      γ * ν.real E ≤ ν.real (project i '' E)) (hv : IsMaxOn (dualE ν) univ v) :
    Laguerre.NullTies ν cost v := by
  apply Laguerre.nullTies_of_isMaxOn_of_sourceExpansion continuous_cost hv
  intro α β hαβ hpos
  obtain ⟨i, hi⟩ := exists_measure_inter_facetInterior_ne_zero (ν := ν) hpos
  have htie := forall_wcost_eq_on_facet_of_measure_ne_zero hi
  obtain ⟨m, hm⟩ := exists_eq_zsmul_ray_of_wcost_eq_on_facet htie
  have htarget := targetVolume_pos (ι := ι) (k := k) hν
  have hmass := mul_lt_mul_of_pos_right hγ htarget
  simp only [one_mul] at hmass
  rcases lt_trichotomy m 0 with hneg | rfl | hpos
  · refine ⟨β, α, γ, (zero_lt_one.trans hγ).le, hmass,
      hasSourceExpansion_of_facet_tie (neg_pos.2 hneg) ?_ ?_ (hexpand i)⟩
    · intro l
      linarith [hm l]
    · exact fun y hy ↦ (htie y hy).symm
  · exfalso
    apply hαβ
    ext l
    have hl := hm l
    simp only [zero_mul, sub_eq_zero, Nat.cast_inj] at hl
    exact hl
  · refine ⟨α, β, γ, (zero_lt_one.trans hγ).le, hmass,
      hasSourceExpansion_of_facet_tie hpos ?_ htie (hexpand i)⟩
    intro l
    linarith [hm l]

/-- Every maximizer solves the original monomial equal-volume problem under the projection
inequality, in every degree. -/
theorem isEqualVolume_of_isMaxOn_of_facetExpansion {v : Site ι k → ℝ} {γ : ℝ}
    (hν : ν univ ≠ 0) (hγ : 1 < γ)
    (hexpand : ∀ (i : ι) (E : Set (SimplexBoundary ι)), MeasurableSet E → E ⊆ facet i →
      γ * ν.real E ≤ ν.real (project i '' E)) (hv : IsMaxOn (dualE ν) univ v) :
    IsEqualVolume ν v :=
  Laguerre.cellVolumes_eq_of_isMaxOn continuous_cost sum_targetVolume hv
    (nullTies_of_isMaxOn_of_facetExpansion hν hγ hexpand hv)

/-- Symmetry-free existence for the original monomial sites, with the geometric projection
inequality stated explicitly as the remaining source-measure input. -/
theorem exists_isEqualVolume_of_facetExpansion {γ : ℝ} (hν : ν univ ≠ 0) (hγ : 1 < γ)
    (hexpand : ∀ (i : ι) (E : Set (SimplexBoundary ι)), MeasurableSet E → E ⊆ facet i →
      γ * ν.real E ≤ ν.real (project i '' E)) :
    ∃ v : Site ι k → ℝ, IsEqualVolume ν v ∧ IsMaxOn (dualE ν) univ v := by
  obtain ⟨v, hv⟩ := Laguerre.exists_isMaxOn_dual (μ := ν) continuous_cost
    (fun _ ↦ targetVolume_pos hν) (sum_targetVolume (k := k))
  exact ⟨v, isEqualVolume_of_isMaxOn_of_facetExpansion hν hγ hexpand hv, hv⟩

end Measure

end Posture.SourceProjection
