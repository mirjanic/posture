import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Analysis.Normed.Group.Real
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Topology.Order.Lattice

/-!
# Laguerre cells of a finite family of costs

Let `c : A → X → ℝ` be a finite family of *costs* on a space `X`, indexed by *sites* `a : A`.
A *weight vector* `v : A → ℝ` turns them into the weighted costs `c a x + v a`. Their lower
envelope is `L^v(x) = min_a (c a x + v a)`, and the closed *Laguerre cell* of a site `a` is the
set of points where `a` attains this minimum, ties included. These are the cells of a
semi-discrete optimal transport problem. On the simplex boundary they become the cells `𝕃^v_α`
of Section 2 of the paper (see `Posture.lagCell`).

This file sets up the definitions and the facts that hold for any finite family of costs.

## Main definitions

* `Posture.Laguerre.envelope c v`: the lower envelope `L^v`.
* `Posture.Laguerre.cell c v a`: the closed Laguerre cell of `a`.
* `Posture.Laguerre.margin c v a`: the margin `h^v_a = c_a + v_a - L^v`.
* `Posture.Laguerre.cellVolumes μ c v`: the cell volumes `a ↦ μ(cell c v a)`.
* `Posture.Laguerre.NullTies μ c v`: distinct cells meet in `μ`-null sets.

## Main statements

* `Posture.Laguerre.iUnion_cell`: the cells cover `X`.
* `Posture.Laguerre.isClosed_cell`: cells of continuous costs are closed.
* `Posture.Laguerre.cell_subset_cell_of_forall_sub_le`: if a site's weight rises by the
  largest amount, its new cell lies inside its old one. This is the first step of the
  comparison principle.
* `Posture.Laguerre.envelope_sub_envelope_eq_of_mem_cell`,
  `Posture.Laguerre.envelope_sub_envelope_le_of_mem_cell`: the two estimates on `L^v - L^f`
  used in the comparison principle.
* `Posture.Laguerre.sum_cellVolumes_of_nullTies`: with null ties the cell volumes add up
  to the total mass.

## References

* P. Berglund, T. Hübsch, V. Jejjala, V. Mirjanić, C. Mishra, *Balanced metric potentials at
  the large complex structure limit*, Section 2.
-/

open MeasureTheory Set Filter
open scoped Topology

namespace Posture.Laguerre

variable {X A : Type*}

/-- The lower envelope `L^v(x) = min_a (c a x + v a)` of the weighted costs. For an empty
family of sites this is the junk value `0`. -/
noncomputable def envelope (c : A → X → ℝ) (v : A → ℝ) (x : X) : ℝ :=
  ⨅ a, c a x + v a

/-- The closed Laguerre cell of the site `a`: the points where the weighted cost of `a` is
minimal among all sites, ties included. -/
def cell (c : A → X → ℝ) (v : A → ℝ) (a : A) : Set X :=
  {x | ∀ b, c a x + v a ≤ c b x + v b}

/-- The margin `h^v_a(x) = c a x + v a - L^v(x)`. It is nonnegative and vanishes exactly on the
cell of `a`. -/
noncomputable def margin (c : A → X → ℝ) (v : A → ℝ) (a : A) (x : X) : ℝ :=
  c a x + v a - envelope c v x

/-- The vector of cell volumes `a ↦ μ(cell c v a)`, as real numbers. -/
noncomputable def cellVolumes [MeasurableSpace X] (μ : Measure X) (c : A → X → ℝ)
    (v : A → ℝ) : A → ℝ :=
  fun a ↦ μ.real (cell c v a)

/-- The cells of distinct sites meet in `μ`-null sets. -/
def NullTies [MeasurableSpace X] (μ : Measure X) (c : A → X → ℝ) (v : A → ℝ) : Prop :=
  Pairwise fun a b ↦ μ (cell c v a ∩ cell c v b) = 0

/-- Membership in a cell, unfolded. -/
theorem mem_cell {c : A → X → ℝ} {v : A → ℝ} {a : A} {x : X} :
    x ∈ cell c v a ↔ ∀ b, c a x + v a ≤ c b x + v b :=
  Iff.rfl

section General

variable {c : A → X → ℝ} {v : A → ℝ}

/-- A cell is the intersection of the half-spaces where its site beats each other site. -/
theorem cell_eq_iInter (a : A) : cell c v a = ⋂ b, {x | c a x + v a ≤ c b x + v b} := by
  ext x
  simp [mem_cell]

/-- A point in two cells is a tie between their sites. -/
theorem add_eq_add_of_mem_cell_inter {a b : A} {x : X} (hx : x ∈ cell c v a ∩ cell c v b) :
    c a x + v a = c b x + v b :=
  le_antisymm (hx.1 b) (hx.2 a)

/-- Adding a constant to all weights does not move the cells. -/
theorem cell_add_const (t : ℝ) (a : A) : cell c (fun b ↦ v b + t) a = cell c v a := by
  ext x
  simp only [mem_cell, ← add_assoc, add_le_add_iff_right]

/-- **First step of the comparison principle.** If the site `a` maximises `v - f`, then its cell
for the weights `v` lies inside its cell for the weights `f`. -/
theorem cell_subset_cell_of_forall_sub_le {f : A → ℝ} {a : A}
    (h : ∀ b, v b - f b ≤ v a - f a) : cell c v a ⊆ cell c f a := by
  intro x hx b
  linarith [hx b, h b]

/-- The cells of continuous costs are closed. -/
theorem isClosed_cell [TopologicalSpace X] (hc : ∀ a, Continuous (c a)) (a : A) :
    IsClosed (cell c v a) := by
  rw [cell_eq_iInter]
  exact isClosed_iInter fun b ↦
    isClosed_le ((hc a).add continuous_const) ((hc b).add continuous_const)

/-- The cells of continuous costs are measurable. -/
theorem measurableSet_cell [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
    (hc : ∀ a, Continuous (c a)) (a : A) : MeasurableSet (cell c v a) :=
  (isClosed_cell hc a).measurableSet

/-- Near a point outside a cell of continuous costs, there are no points of the cell. -/
theorem eventually_notMem_cell [TopologicalSpace X] (hc : ∀ a, Continuous (c a)) {a : A}
    {x : X} (hx : x ∉ cell c v a) : ∀ᶠ y in 𝓝 x, y ∉ cell c v a :=
  (isClosed_cell hc a).isOpen_compl.mem_nhds hx

end General

section Finite

variable [Finite A] {c : A → X → ℝ} {v w : A → ℝ}

/-- The envelope lies below every weighted cost. -/
theorem envelope_le (a : A) (x : X) : envelope c v x ≤ c a x + v a :=
  ciInf_le (Set.finite_range _).bddBelow a

/-- Some site attains the envelope. -/
theorem exists_eq_envelope [Nonempty A] (x : X) : ∃ a, c a x + v a = envelope c v x :=
  Finite.ciInf_mem fun a ↦ c a x + v a

/-- A point lies in the cell of `a` exactly when `a` attains the envelope there. -/
theorem mem_cell_iff_eq_envelope [Nonempty A] {a : A} {x : X} :
    x ∈ cell c v a ↔ c a x + v a = envelope c v x :=
  ⟨fun h ↦ le_antisymm (le_ciInf h) (envelope_le a x), fun h b ↦ h ▸ envelope_le b x⟩

/-- On the cell of `a`, the envelope is the weighted cost of `a`. -/
theorem envelope_eq_of_mem_cell [Nonempty A] {a : A} {x : X} (hx : x ∈ cell c v a) :
    envelope c v x = c a x + v a :=
  (mem_cell_iff_eq_envelope.1 hx).symm

/-- The margin is nonnegative. -/
theorem margin_nonneg (a : A) (x : X) : 0 ≤ margin c v a x :=
  sub_nonneg.2 (envelope_le a x)

/-- The cell of `a` is the zero set of its margin. -/
theorem mem_cell_iff_margin_eq_zero [Nonempty A] {a : A} {x : X} :
    x ∈ cell c v a ↔ margin c v a x = 0 := by
  rw [mem_cell_iff_eq_envelope, margin, sub_eq_zero]

/-- The cells cover the space. -/
theorem iUnion_cell [Nonempty A] : ⋃ a, cell c v a = univ :=
  eq_univ_of_forall fun x ↦
    mem_iUnion.2 ((exists_eq_envelope x).imp fun _ ha ↦ mem_cell_iff_eq_envelope.2 ha)

/-- Raising every weight by at most `t` raises the envelope by at most `t`. -/
theorem envelope_le_envelope_add [Nonempty A] {t : ℝ} (h : ∀ a, v a ≤ w a + t) (x : X) :
    envelope c v x ≤ envelope c w x + t := by
  obtain ⟨a, ha⟩ := exists_eq_envelope (c := c) (v := w) x
  linarith [envelope_le (c := c) (v := v) a x, h a]

/-- The envelope is monotone in the weights. -/
theorem envelope_mono [Nonempty A] (h : ∀ a, v a ≤ w a) (x : X) :
    envelope c v x ≤ envelope c w x := by
  simpa using envelope_le_envelope_add (t := 0) (by simpa using h) x

/-- Adding a constant to all weights shifts the envelope by that constant. -/
theorem envelope_add_const [Nonempty A] (t : ℝ) (x : X) :
    envelope c (fun b ↦ v b + t) x = envelope c v x + t := by
  have h := envelope_le_envelope_add (c := c) (v := v) (w := fun b ↦ v b + t) (t := -t)
    (fun _ ↦ by linarith) x
  exact le_antisymm (envelope_le_envelope_add (fun _ ↦ le_rfl) x) (by linarith)

/-- The envelope is the finite infimum of the weighted costs. -/
theorem envelope_eq_inf' [Fintype A] [Nonempty A] (x : X) :
    envelope c v x = Finset.univ.inf' Finset.univ_nonempty fun a ↦ c a x + v a := by
  obtain ⟨a, ha⟩ := exists_eq_envelope (c := c) (v := v) x
  exact le_antisymm (Finset.le_inf' _ _ fun b _ ↦ envelope_le b x)
    (ha ▸ Finset.inf'_le _ (Finset.mem_univ a))

/-- The envelope of continuous costs is continuous. -/
theorem continuous_envelope [TopologicalSpace X] (hc : ∀ a, Continuous (c a)) :
    Continuous (envelope c v) := by
  cases isEmpty_or_nonempty A
  · rw [show envelope c v = fun _ ↦ 0 from funext fun _ ↦ Real.iInf_of_isEmpty _]
    exact continuous_const
  · have := Fintype.ofFinite A
    simp_rw [funext fun x ↦ envelope_eq_inf' (c := c) (v := v) x]
    exact Continuous.finset_inf'_apply _ fun a _ ↦ (hc a).add continuous_const

/-- The margin of continuous costs is continuous. -/
theorem continuous_margin [TopologicalSpace X] (hc : ∀ a, Continuous (c a)) (a : A) :
    Continuous (margin c v a) :=
  ((hc a).add continuous_const).sub (continuous_envelope hc)

/-- **Second step of the comparison principle.** On the cell, for `v`, of a site maximising
`v - f`, the envelopes differ by that maximum. -/
theorem envelope_sub_envelope_eq_of_mem_cell [Nonempty A] {f : A → ℝ} {a : A}
    (h : ∀ b, v b - f b ≤ v a - f a) {x : X} (hx : x ∈ cell c v a) :
    envelope c v x - envelope c f x = v a - f a := by
  rw [envelope_eq_of_mem_cell hx, envelope_eq_of_mem_cell (cell_subset_cell_of_forall_sub_le h hx)]
  ring

/-- **Third step of the comparison principle.** On the cell, for `f`, of a site `b`, the
envelopes differ by at most `v b - f b`. -/
theorem envelope_sub_envelope_le_of_mem_cell [Nonempty A] {f : A → ℝ} {b : A} {x : X}
    (hx : x ∈ cell c f b) : envelope c v x - envelope c f x ≤ v b - f b := by
  rw [envelope_eq_of_mem_cell hx]
  linarith [envelope_le (c := c) (v := v) b x]

/-- Lowering the weight of `a` by `ε ≥ 0` lowers the envelope by `max (ε - h_a) 0`, where `h_a`
is the margin of `a`. -/
theorem envelope_sub_single [DecidableEq A] [Nonempty A] {ε : ℝ} (hε : 0 ≤ ε) (a : A) (x : X) :
    envelope c (v - ε • Pi.single a 1) x = envelope c v x - max (ε - margin c v a x) 0 := by
  have hv (b : A) : (v - ε • Pi.single a 1 : A → ℝ) b = v b - if b = a then ε else 0 := by
    simp [Pi.single_apply]
  have hm : margin c v a x = c a x + v a - envelope c v x := rfl
  refine le_antisymm ?_ (le_ciInf fun b ↦ ?_)
  · rcases le_or_gt (margin c v a x) ε with h | h
    · have := envelope_le (c := c) (v := v - ε • Pi.single a 1) a x
      simp only [hv, ↓reduceIte] at this
      rw [max_eq_left (by linarith)]
      linarith
    · obtain ⟨b, hb⟩ := exists_eq_envelope (c := c) (v := v) x
      have hba : b ≠ a := by rintro rfl; rw [hm, hb, sub_self] at h; linarith
      have := envelope_le (c := c) (v := v - ε • Pi.single a 1) b x
      simp only [hv, hba, ↓reduceIte, sub_zero] at this
      rw [max_eq_right (by linarith)]
      linarith
  · have h1 := envelope_le (c := c) (v := v) b x
    have h2 := le_max_left (ε - margin c v a x) 0
    have h3 := le_max_right (ε - margin c v a x) 0
    rw [hv]
    split_ifs with hb
    · subst hb; linarith
    · linarith

end Finite

section Volumes

variable [MeasurableSpace X] {μ : Measure X} {c : A → X → ℝ} {v : A → ℝ}

/-- Cell volumes are nonnegative. -/
theorem cellVolumes_nonneg (a : A) : 0 ≤ cellVolumes μ c v a :=
  measureReal_nonneg

/-- Cell volumes are at most the total mass. -/
theorem cellVolumes_le [IsFiniteMeasure μ] (a : A) : cellVolumes μ c v a ≤ μ.real univ :=
  measureReal_mono (subset_univ _)

end Volumes

section Fintype

variable [Fintype A] {c : A → X → ℝ} {v w : A → ℝ}

/-- The envelope is `1`-Lipschitz in the weights, for the sup norm. -/
theorem abs_envelope_sub_envelope_le [Nonempty A] (x : X) :
    |envelope c v x - envelope c w x| ≤ ‖v - w‖ := by
  have h (a : A) : |v a - w a| ≤ ‖v - w‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (v - w) a
  rw [abs_le]
  constructor
  · linarith [envelope_le_envelope_add (c := c) (v := w) (w := v) (t := ‖v - w‖)
      (fun a ↦ by linarith [neg_abs_le (v a - w a), h a]) x]
  · linarith [envelope_le_envelope_add (c := c) (v := v) (w := w) (t := ‖v - w‖)
      (fun a ↦ by linarith [le_abs_self (v a - w a), h a]) x]

variable [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X}
  [IsFiniteMeasure μ]

omit [TopologicalSpace X] [OpensMeasurableSpace X] [IsFiniteMeasure μ] in
/-- The cell volumes add up to at least the total mass, since the cells cover. -/
theorem measureReal_univ_le_sum_cellVolumes [Nonempty A] :
    μ.real univ ≤ ∑ a, cellVolumes μ c v a := by
  simpa [iUnion_cell, cellVolumes] using measureReal_iUnion_fintype_le (μ := μ) (cell c v)

omit [TopologicalSpace X] [OpensMeasurableSpace X] in
/-- **Inclusion–exclusion for a finite cover.** If measurable sets `s a` cover the space, then
for `a ≠ b` the total mass plus `μ(s a ∩ s b)` is at most the sum of the masses. -/
theorem measureReal_univ_add_inter_le_sum {s : A → Set X} (hs : ∀ a, MeasurableSet (s a))
    (hcov : ⋃ a, s a = univ) {a b : A} (hab : a ≠ b) :
    μ.real univ + μ.real (s a ∩ s b) ≤ ∑ c, μ.real (s c) := by
  classical
  have hcover : univ ⊆ (s a ∪ s b) ∪ ⋃ c ∈ (Finset.univ.erase a).erase b, s c := by
    rw [← hcov]
    refine iUnion_subset fun c x hx ↦ ?_
    by_cases hca : c = a
    · subst hca; exact Or.inl (Or.inl hx)
    by_cases hcb : c = b
    · subst hcb; exact Or.inl (Or.inr hx)
    exact Or.inr (mem_biUnion (by simp [hca, hcb]) hx)
  have h1 := (measureReal_mono (μ := μ) hcover).trans (measureReal_union_le _ _)
  have h2 := measureReal_biUnion_finset_le (μ := μ) ((Finset.univ.erase a).erase b) s
  have h3 := measureReal_union_add_inter (μ := μ) (s := s a) (hs b)
  have h4 : ∑ c, μ.real (s c) = μ.real (s a) +
      (μ.real (s b) + ∑ c ∈ (Finset.univ.erase a).erase b, μ.real (s c)) := by
    rw [Finset.add_sum_erase _ (fun c ↦ μ.real (s c))
        (by simp [hab.symm] : b ∈ Finset.univ.erase a),
      Finset.add_sum_erase _ (fun c ↦ μ.real (s c)) (Finset.mem_univ a)]
  linarith

/-- If distinct cells meet in null sets, the cell volumes add up to the total mass. -/
theorem sum_cellVolumes_of_nullTies [Nonempty A] (hc : ∀ a, Continuous (c a))
    (h : NullTies μ c v) : ∑ a, cellVolumes μ c v a = μ.real univ := by
  have := measure_biUnion_finset₀ (μ := μ) (s := Finset.univ) (f := cell c v)
    (fun a _ b _ hab ↦ h hab) fun a _ ↦ (measurableSet_cell hc a).nullMeasurableSet
  simp only [Finset.mem_univ, iUnion_true, iUnion_cell] at this
  simp only [cellVolumes, Measure.real, this, ENNReal.toReal_sum fun a _ ↦ measure_ne_top μ _]

/-- Conversely, if the cell volumes add up to at most the total mass, then distinct cells meet
in null sets. -/
theorem nullTies_of_sum_cellVolumes_le (hc : ∀ a, Continuous (c a))
    (h : ∑ a, cellVolumes μ c v a ≤ μ.real univ) : NullTies μ c v := by
  intro a b hab
  have : Nonempty A := ⟨a⟩
  have := measureReal_univ_add_inter_le_sum (μ := μ) (measurableSet_cell (v := v) hc) iUnion_cell
    hab
  exact (measureReal_eq_zero_iff).1 (le_antisymm (by simp only [cellVolumes] at h; linarith)
    measureReal_nonneg)

end Fintype

end Posture.Laguerre
