import Mathlib.Analysis.InnerProductSpace.Continuous
import Posture.Laguerre.Basic

/-!
# Walls, widths, and the stability of adjacency

Facts about the Laguerre cells of a finite family of costs, used to read Hessians and metrics off
equal-volume cells.

**Widths.** Let three sites `a`, `b`, `b'` have costs that differ by a function `ℓ`:
`c b = c a + ℓ` and `c b' = c a - ℓ` (on a lattice of sites with affine costs, `b` and `b'`
are the neighbours of `a` in the directions `±u`, and `ℓ` is the functional of `u`). Then on
the cell of `a` the function `ℓ` stays between the two walls, so it varies by at most the
second difference `v b + v b' - 2 v a` of the weights, with equality when both walls are
reached. This is the exact identity "width = second difference" behind the dictionary.

**Stability of adjacency.** Two disjoint cells stay disjoint when the weights move by less than
some `ε > 0`, provided a sublevel set of the margin of one of them is compact (for instance, the
space is compact, or the costs are affine and the cell is bounded). Conversely, for linear costs
on a real inner product space, two cells that meet at a point where every other site is strictly
worse still meet after a small change of the weights. Hence the neighbours of a cell can only be
lost under small perturbations, and none is lost or gained when every neighbour is a strict one.
This is the abstract core of the Delaunay stability lemma (Lemma 1 of the general-n note): there
the weights are the rescaled balanced weights near a site and `v` is their quadratic limit, whose
cells are the Voronoi cells of the lattice for the Hessian.

## Main statements

* `Posture.Laguerre.sub_le_of_mem_cell`, `Posture.Laguerre.le_sub_of_mem_cell`:
  `ℓ` lies between the two walls on the cell.
* `Posture.Laguerre.sub_le_secondDiff`: the variation of `ℓ` over the cell is at most the
  second difference.
* `Posture.Laguerre.isGreatest_variation`: when both walls meet the cell, the second
  difference is the largest variation.
* `Posture.Laguerre.exists_cell_inter_eq_empty_of_isCompact`: disjoint cells stay disjoint
  under small changes of the weights.
* `Posture.Laguerre.eventually_adjacent_imp_adjacent`: near `v`, every neighbour of the cell
  of `a` is a neighbour for `v`.
* `Posture.Laguerre.eventually_cell_inter_nonempty`: strict neighbours persist.
* `Posture.Laguerre.eventually_adjacent_iff`: if every neighbour is strict, the neighbours
  of the cell of `a` are the same for all weights near `v`.
* `Posture.Laguerre.eventually_neighbours_eq_of_tendsto`: the stencil theorem in abstract
  form, for weights converging to `v` along any filter.
* `Posture.Laguerre.eventually_width_eq_secondDiff`: eventually each width is the second
  difference of the weights, and these converge to those of `v`.
-/

open Set Filter Topology
open scoped RealInnerProductSpace

namespace Posture.Laguerre

variable {X A : Type*} {c : A → X → ℝ} {v : A → ℝ}

section Widths

variable {a b b' : A} {ℓ : X → ℝ}

/-- On the cell of `a`, the functional `ℓ` lies above the wall shared with the neighbour `b`
whose cost is `c a + ℓ`. -/
theorem sub_le_of_mem_cell (hb : ∀ x, c b x = c a x + ℓ x) {x : X} (hx : x ∈ cell c v a) :
    v a - v b ≤ ℓ x := by
  have := hx b
  rw [hb] at this
  linarith

/-- On the cell of `a`, the functional `ℓ` lies below the wall shared with the neighbour `b'`
whose cost is `c a - ℓ`. -/
theorem le_sub_of_mem_cell (hb' : ∀ x, c b' x = c a x - ℓ x) {x : X} (hx : x ∈ cell c v a) :
    ℓ x ≤ v b' - v a := by
  have := hx b'
  rw [hb'] at this
  linarith

/-- The functional `ℓ` varies over the cell of `a` by at most the second difference
`v b + v b' - 2 v a` of the weights. -/
theorem sub_le_secondDiff (hb : ∀ x, c b x = c a x + ℓ x) (hb' : ∀ x, c b' x = c a x - ℓ x)
    {x y : X} (hx : x ∈ cell c v a) (hy : y ∈ cell c v a) :
    ℓ x - ℓ y ≤ v b + v b' - 2 * v a := by
  have h1 := le_sub_of_mem_cell hb' hx
  have h2 := sub_le_of_mem_cell hb hy
  linarith

/-- A point of the cell of `a` on the wall with `b'` is where `ℓ` is largest. -/
theorem eq_of_mem_cell_inter_sub (hb' : ∀ x, c b' x = c a x - ℓ x) {x : X}
    (hx : x ∈ cell c v a ∩ cell c v b') : ℓ x = v b' - v a := by
  have := add_eq_add_of_mem_cell_inter hx
  rw [hb'] at this
  linarith

/-- A point of the cell of `a` on the wall with `b` is where `ℓ` is smallest. -/
theorem eq_of_mem_cell_inter_add (hb : ∀ x, c b x = c a x + ℓ x) {x : X}
    (hx : x ∈ cell c v a ∩ cell c v b) : ℓ x = v a - v b := by
  have := add_eq_add_of_mem_cell_inter hx
  rw [hb] at this
  linarith

/-- **Width equals second difference.** When the cell of `a` meets both walls, the largest
variation of `ℓ` over the cell is exactly the second difference `v b + v b' - 2 v a`. -/
theorem isGreatest_variation (hb : ∀ x, c b x = c a x + ℓ x)
    (hb' : ∀ x, c b' x = c a x - ℓ x) {x y : X} (hx : x ∈ cell c v a ∩ cell c v b')
    (hy : y ∈ cell c v a ∩ cell c v b) :
    IsGreatest {t | ∃ p ∈ cell c v a, ∃ q ∈ cell c v a, t = ℓ p - ℓ q}
      (v b + v b' - 2 * v a) := by
  refine ⟨⟨x, hx.1, y, hy.1, ?_⟩, ?_⟩
  · rw [eq_of_mem_cell_inter_sub hb' hx, eq_of_mem_cell_inter_add hb hy]
    ring
  · rintro t ⟨p, hp, q, hq, rfl⟩
    exact sub_le_secondDiff hb hb' hp hq

end Widths

section Stability

variable [TopologicalSpace X]

/-- **Disjoint cells stay disjoint.** Let the cells of `a` and `b` be disjoint for the weights `v`,
with continuous costs, and let the sublevel set `{margin c v a ≤ δ}` be compact for some `δ > 0`.
Then the cells stay disjoint for all weights within some `ε > 0` of `v` in the sup norm. -/
theorem exists_cell_inter_eq_empty_of_isCompact [Fintype A] (hc : ∀ a, Continuous (c a)) {a b : A}
    (h : cell c v a ∩ cell c v b = ∅) {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact {x | margin c v a x ≤ δ}) :
    ∃ ε > 0, ∀ w : A → ℝ, ‖w - v‖ < ε → cell c w a ∩ cell c w b = ∅ := by
  have hne : Nonempty A := ⟨a⟩
  -- the larger of the two margins is positive everywhere
  set m : X → ℝ := fun x ↦ max (margin c v a x) (margin c v b x) with hm
  have hmc : Continuous m := (continuous_margin hc a).max (continuous_margin hc b)
  have hpos : ∀ x, 0 < m x := by
    intro x
    by_contra hle
    rw [not_lt] at hle
    have ha : margin c v a x = 0 :=
      le_antisymm ((le_max_left _ _).trans hle) (margin_nonneg a x)
    have hb : margin c v b x = 0 :=
      le_antisymm ((le_max_right _ _).trans hle) (margin_nonneg b x)
    have hx : x ∈ cell c v a ∩ cell c v b :=
      ⟨mem_cell_iff_margin_eq_zero.2 ha, mem_cell_iff_margin_eq_zero.2 hb⟩
    rw [h] at hx
    exact hx
  -- so it has a positive lower bound `m₀` on the compact sublevel set
  obtain ⟨m₀, hm₀, hmK⟩ : ∃ m₀ > 0, ∀ x ∈ {x | margin c v a x ≤ δ}, m₀ ≤ m x := by
    rcases {x | margin c v a x ≤ δ}.eq_empty_or_nonempty with hK0 | hK0
    · exact ⟨1, one_pos, fun x hx ↦ by rw [hK0] at hx; exact hx.elim⟩
    · obtain ⟨x₀, -, hx₀⟩ := hK.exists_isMinOn hK0 hmc.continuousOn
      exact ⟨m x₀, hpos x₀, fun x hx ↦ hx₀ hx⟩
  refine ⟨min δ m₀ / 2, half_pos (lt_min hδ hm₀), fun w hw ↦ ?_⟩
  refine eq_empty_iff_forall_notMem.2 fun x hx ↦ ?_
  -- for `w` both margins vanish at `x`; for `v` they are then below `min δ m₀`
  have hwa : margin c w a x = 0 := mem_cell_iff_margin_eq_zero.1 hx.1
  have hwb : margin c w b x = 0 := mem_cell_iff_margin_eq_zero.1 hx.2
  have henv : |envelope c v x - envelope c w x| ≤ ‖v - w‖ := abs_envelope_sub_envelope_le x
  have hvw : ‖v - w‖ = ‖w - v‖ := norm_sub_rev v w
  have hca : |v a - w a| ≤ ‖w - v‖ := by
    have := norm_le_pi_norm (v - w) a
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    rwa [← hvw]
  have hcb : |v b - w b| ≤ ‖w - v‖ := by
    have := norm_le_pi_norm (v - w) b
    rw [Pi.sub_apply, Real.norm_eq_abs] at this
    rwa [← hvw]
  have hva : margin c v a x < min δ m₀ := by
    simp only [margin] at hwa ⊢
    rw [abs_le] at henv hca
    linarith [henv.1, henv.2, hca.1, hca.2]
  have hvb : margin c v b x < min δ m₀ := by
    simp only [margin] at hwb ⊢
    rw [abs_le] at henv hcb
    linarith [henv.1, henv.2, hcb.1, hcb.2]
  have hxK : x ∈ {x | margin c v a x ≤ δ} := (hva.trans_le (min_le_left _ _)).le
  have hlow := hmK x hxK
  have : m x < m₀ :=
    max_lt (hva.trans_le (min_le_right _ _)) (hvb.trans_le (min_le_right _ _))
  linarith

/-- **Disjoint cells stay disjoint**, on a compact space. -/
theorem exists_cell_inter_eq_empty [Fintype A] [CompactSpace X] (hc : ∀ a, Continuous (c a))
    {a b : A} (h : cell c v a ∩ cell c v b = ∅) :
    ∃ ε > 0, ∀ w : A → ℝ, ‖w - v‖ < ε → cell c w a ∩ cell c w b = ∅ :=
  have : Nonempty A := ⟨a⟩
  exists_cell_inter_eq_empty_of_isCompact hc h one_pos
    (isClosed_le (continuous_margin hc a) continuous_const).isCompact

/-- **Neighbours can only be lost.** If `{margin c v a ≤ δ}` is compact for some `δ > 0`, then for
all weights near `v`, every site whose cell meets the cell of `a` already did so for `v`. -/
theorem eventually_adjacent_imp_adjacent [Finite A] (hc : ∀ a, Continuous (c a)) {a : A}
    {δ : ℝ} (hδ : 0 < δ) (hK : IsCompact {x | margin c v a x ≤ δ}) :
    ∀ᶠ w in 𝓝 v, ∀ b, (cell c w a ∩ cell c w b).Nonempty →
      (cell c v a ∩ cell c v b).Nonempty := by
  have := Fintype.ofFinite A
  rw [eventually_all]
  intro b
  by_cases hb : (cell c v a ∩ cell c v b).Nonempty
  · exact Eventually.of_forall fun _ _ ↦ hb
  obtain ⟨ε, hε, hw⟩ :=
    exists_cell_inter_eq_empty_of_isCompact hc (not_nonempty_iff_eq_empty.1 hb) hδ hK
  filter_upwards [Metric.ball_mem_nhds v hε] with w hwv hne
  rw [Metric.mem_ball, dist_eq_norm] at hwv
  exact absurd (hw w hwv) (nonempty_iff_ne_empty.1 hne)

/-- **Adjacency can only be lost**, on a compact space: for all weights near `v`, any two sites
whose cells meet already have meeting cells for `v`. -/
theorem eventually_adjacent_imp_adjacent_of_compactSpace [Finite A] [CompactSpace X]
    (hc : ∀ a, Continuous (c a)) :
    ∀ᶠ w in 𝓝 v, ∀ a b, (cell c w a ∩ cell c w b).Nonempty →
      (cell c v a ∩ cell c v b).Nonempty := by
  rw [eventually_all]
  intro a
  have : Nonempty A := ⟨a⟩
  exact eventually_adjacent_imp_adjacent hc one_pos
    (isClosed_le (continuous_margin hc a) continuous_const).isCompact

end Stability

section Affine

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Finite A]

/-- Linear costs `x ↦ ⟪p a, x⟫` on a real inner product space. With the weights they give the
affine costs of a Laguerre problem; in the paper's cost `2 α·y + f_α`, `p α = 2 α`. -/
abbrev linearCost (p : A → E) : A → E → ℝ := fun a x ↦ ⟪p a, x⟫

/-- **Strict neighbours persist.** For linear costs, let the cells of `a` and `b` meet at a point
`x` where every other site is strictly worse, and let `p a ≠ p b`. Then the cells of `a` and `b`
meet for all weights near `v`: the foot of `x` on the moved wall of `a` and `b` lies in both. -/
theorem eventually_cell_inter_nonempty {p : A → E} {a b : A} (hab : p a ≠ p b) {x : E}
    (hx : x ∈ cell (linearCost p) v a ∩ cell (linearCost p) v b)
    (hstrict : ∀ e, e ≠ a → e ≠ b → ⟪p a, x⟫ + v a < ⟪p e, x⟫ + v e) :
    ∀ᶠ w in 𝓝 v, (cell (linearCost p) w a ∩ cell (linearCost p) w b).Nonempty := by
  obtain ⟨n, hn_def⟩ : ∃ n : E, n = p a - p b := ⟨_, rfl⟩
  have hn : ‖n‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 (hn_def ▸ sub_ne_zero.2 hab))
  have hnn : ⟪p a, n⟫ - ⟪p b, n⟫ = ‖n‖ ^ 2 := by
    rw [← inner_sub_left, ← hn_def, real_inner_self_eq_norm_sq]
  -- the point on the wall of `a` and `b` for the weights `w`, reached from `x` along `n`
  obtain ⟨y, hy_def⟩ : ∃ y : (A → ℝ) → E,
      y = fun w ↦ x - ((⟪p a, x⟫ + w a - (⟪p b, x⟫ + w b)) / ‖n‖ ^ 2) • n := ⟨_, rfl⟩
  have htie : ∀ w, ⟪p a, y w⟫ + w a = ⟪p b, y w⟫ + w b := by
    intro w
    have key : (⟪p a, x⟫ + w a - (⟪p b, x⟫ + w b)) / ‖n‖ ^ 2 * ⟪p a, n⟫
        - (⟪p a, x⟫ + w a - (⟪p b, x⟫ + w b)) / ‖n‖ ^ 2 * ⟪p b, n⟫
        = ⟪p a, x⟫ + w a - (⟪p b, x⟫ + w b) := by
      rw [← mul_sub, hnn, div_mul_cancel₀ _ hn]
    simp only [hy_def, inner_sub_right, inner_smul_right]
    linarith
  have hyv : y v = x := by
    have h0 : ⟪p a, x⟫ + v a - (⟪p b, x⟫ + v b) = 0 :=
      sub_eq_zero.2 (add_eq_add_of_mem_cell_inter hx)
    simp only [hy_def, h0, zero_div, zero_smul, sub_zero]
  have hcy : Continuous y := by
    rw [hy_def]
    fun_prop
  -- every other site stays strictly worse at the moved point
  have hother : ∀ᶠ w in 𝓝 v, ∀ e, e ≠ a → e ≠ b → ⟪p a, y w⟫ + w a < ⟪p e, y w⟫ + w e := by
    rw [eventually_all]
    intro e
    by_cases hea : e = a
    · exact Eventually.of_forall fun _ h _ ↦ absurd hea h
    by_cases heb : e = b
    · exact Eventually.of_forall fun _ _ h ↦ absurd heb h
    have h1 : Continuous fun w : A → ℝ ↦ ⟪p a, y w⟫ + w a :=
      (continuous_const.inner hcy).add (continuous_apply a)
    have h2 : Continuous fun w : A → ℝ ↦ ⟪p e, y w⟫ + w e :=
      (continuous_const.inner hcy).add (continuous_apply e)
    have hlt : ⟪p a, y v⟫ + v a < ⟪p e, y v⟫ + v e := by
      rw [hyv]
      exact hstrict e hea heb
    exact (h1.continuousAt.eventually_lt h2.continuousAt hlt).mono fun w hw _ _ ↦ hw
  refine hother.mono fun w hw ↦ ⟨y w, fun e ↦ ?_, fun e ↦ ?_⟩
  · change ⟪p a, y w⟫ + w a ≤ ⟪p e, y w⟫ + w e
    by_cases hea : e = a
    · rw [hea]
    by_cases heb : e = b
    · rw [heb]
      exact (htie w).le
    exact (hw e hea heb).le
  · change ⟪p b, y w⟫ + w b ≤ ⟪p e, y w⟫ + w e
    rw [← htie w]
    by_cases hea : e = a
    · rw [hea]
    by_cases heb : e = b
    · rw [heb]
      exact (htie w).le
    exact (hw e hea heb).le

/-- **Exact stability of a cell with strict neighbours.** For linear costs, let
`{margin ≤ δ}` be compact for the cell of `a`, and let every site whose cell meets that of `a`
meet it at a point where all other sites are strictly worse. Then for all weights near `v` the
sites whose cells meet the cell of `a` are exactly those for `v`. -/
theorem eventually_adjacent_iff {p : A → E} {a : A} {δ : ℝ} (hδ : 0 < δ)
    (hK : IsCompact {x | margin (linearCost p) v a x ≤ δ})
    (hgen : ∀ b, b ≠ a → (cell (linearCost p) v a ∩ cell (linearCost p) v b).Nonempty →
      p a ≠ p b ∧ ∃ x ∈ cell (linearCost p) v a ∩ cell (linearCost p) v b,
        ∀ e, e ≠ a → e ≠ b → ⟪p a, x⟫ + v a < ⟪p e, x⟫ + v e) :
    ∀ᶠ w in 𝓝 v, ∀ b, b ≠ a →
      ((cell (linearCost p) w a ∩ cell (linearCost p) w b).Nonempty ↔
        (cell (linearCost p) v a ∩ cell (linearCost p) v b).Nonempty) := by
  have hc : ∀ e, Continuous (linearCost p e) := fun e ↦ continuous_const.inner continuous_id
  have hup := eventually_adjacent_imp_adjacent hc hδ hK
  have hdown : ∀ᶠ w in 𝓝 v, ∀ b, b ≠ a →
      (cell (linearCost p) v a ∩ cell (linearCost p) v b).Nonempty →
        (cell (linearCost p) w a ∩ cell (linearCost p) w b).Nonempty := by
    rw [eventually_all]
    intro b
    by_cases hb : b ≠ a ∧ (cell (linearCost p) v a ∩ cell (linearCost p) v b).Nonempty
    · obtain ⟨hab, x, hx, hstrict⟩ := hgen b hb.1 hb.2
      exact (eventually_cell_inter_nonempty hab hx hstrict).mono fun w hw _ _ ↦ hw
    · exact Eventually.of_forall fun w h1 h2 ↦ absurd ⟨h1, h2⟩ hb
  filter_upwards [hup, hdown] with w h1 h2 b hb
  exact ⟨h1 b, h2 b hb⟩

/-- **The stencil of the limit is reached.** Let the weights `w i` converge to `v` along a filter,
for linear costs, where the cell of `a` for `v` has a compact margin sublevel set and only strict
neighbours. Then eventually the sites whose cells meet the cell of `a` are exactly those for `v`.
This is the abstract form of the stencil theorem: `v` is the quadratic limit of the rescaled
weights, whose cells are the Voronoi cells of the lattice for the Hessian. -/
theorem eventually_neighbours_eq_of_tendsto {ι : Type*} {l : Filter ι} {p : A → E} {a : A}
    {δ : ℝ} (hδ : 0 < δ) (hK : IsCompact {x | margin (linearCost p) v a x ≤ δ})
    (hgen : ∀ b, b ≠ a → (cell (linearCost p) v a ∩ cell (linearCost p) v b).Nonempty →
      p a ≠ p b ∧ ∃ x ∈ cell (linearCost p) v a ∩ cell (linearCost p) v b,
        ∀ e, e ≠ a → e ≠ b → ⟪p a, x⟫ + v a < ⟪p e, x⟫ + v e)
    {w : ι → A → ℝ} (hw : Tendsto w l (𝓝 v)) :
    ∀ᶠ i in l, ∀ b, b ≠ a →
      ((cell (linearCost p) (w i) a ∩ cell (linearCost p) (w i) b).Nonempty ↔
        (cell (linearCost p) v a ∩ cell (linearCost p) v b).Nonempty) :=
  hw.eventually (eventually_adjacent_iff hδ hK hgen)

/-- **Widths converge.** In the setting of `eventually_neighbours_eq_of_tendsto`, let `b` and `b'`
be neighbours of `a` for `v` on opposite sides, `p b - p a = p a - p b'` (the lattice neighbours
`a ± u`). Then eventually the largest variation of `ℓ = ⟪p b - p a, ·⟫` over the cell of `a` is
exactly the second difference `w i b + w i b' - 2 w i a`, and these second differences converge to
`v b + v b' - 2 v a`. -/
theorem eventually_width_eq_secondDiff {ι : Type*} {l : Filter ι} {p : A → E} {a b b' : A}
    {δ : ℝ} (hδ : 0 < δ) (hK : IsCompact {x | margin (linearCost p) v a x ≤ δ})
    (hgen : ∀ b, b ≠ a → (cell (linearCost p) v a ∩ cell (linearCost p) v b).Nonempty →
      p a ≠ p b ∧ ∃ x ∈ cell (linearCost p) v a ∩ cell (linearCost p) v b,
        ∀ e, e ≠ a → e ≠ b → ⟪p a, x⟫ + v a < ⟪p e, x⟫ + v e)
    (hopp : p b' - p a = -(p b - p a)) (hba : b ≠ a) (hb'a : b' ≠ a)
    (hb : (cell (linearCost p) v a ∩ cell (linearCost p) v b).Nonempty)
    (hb' : (cell (linearCost p) v a ∩ cell (linearCost p) v b').Nonempty)
    {w : ι → A → ℝ} (hw : Tendsto w l (𝓝 v)) :
    (∀ᶠ i in l, IsGreatest
        {t | ∃ x ∈ cell (linearCost p) (w i) a, ∃ y ∈ cell (linearCost p) (w i) a,
          t = ⟪p b - p a, x⟫ - ⟪p b - p a, y⟫}
        (w i b + w i b' - 2 * w i a)) ∧
      Tendsto (fun i ↦ w i b + w i b' - 2 * w i a) l (𝓝 (v b + v b' - 2 * v a)) := by
  have hcb : ∀ x, linearCost p b x = linearCost p a x + ⟪p b - p a, x⟫ := by
    intro x
    simp only [linearCost, inner_sub_left]
    ring
  have hcb' : ∀ x, linearCost p b' x = linearCost p a x - ⟪p b - p a, x⟫ := by
    intro x
    have : ⟪p b' - p a, x⟫ = -⟪p b - p a, x⟫ := by rw [hopp, inner_neg_left]
    simp only [linearCost]
    rw [inner_sub_left] at this
    linarith
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_neighbours_eq_of_tendsto hδ hK hgen hw] with i hi
    obtain ⟨y, hy⟩ := (hi b hba).2 hb
    obtain ⟨x, hx⟩ := (hi b' hb'a).2 hb'
    exact isGreatest_variation (ℓ := fun x ↦ ⟪p b - p a, x⟫) hcb hcb' hx hy
  · have hev : Continuous fun u : A → ℝ ↦ u b + u b' - 2 * u a := by fun_prop
    exact (hev.tendsto v).comp hw

end Affine

end Posture.Laguerre
