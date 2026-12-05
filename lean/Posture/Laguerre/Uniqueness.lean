import Posture.Laguerre.Comparison
import Posture.Laguerre.Dual

/-!
# Uniqueness of the dual maximiser

On a compact connected space with a finite measure of full support, two maximisers of the
semi-discrete dual functional differ by a constant, for continuous costs and positive target
masses. No hypothesis on ties is needed: the cells of the maximiser may overlap in sets of
positive measure. So the maximiser inherits every symmetry of the problem.

This is known: Staudt, Hundrieser and Munk prove uniqueness of semi-discrete Kantorovich
potentials for continuous costs and a source with connected support (Example 3 of the reference
below). The proof here uses only the concavity of the dual functional and the steps of the
comparison principle `Posture.Laguerre.exists_eq_add_const_of_le_cellVolumes`:

1. The midpoint `u` of two maximisers `v`, `w` is a maximiser too. So the concavity inequality
   `(L^v + L^w)/2 ≤ L^u` integrates to an equality. It holds almost everywhere, hence
   everywhere by continuity and full support.
2. So every point has a common owner: a site whose closed cells for `v` and for `w` both contain
   it. There `L^v - L^w` equals `v - w` at that site.
3. Let `M` be the maximum of `v - w` and `M'` its largest value below `M`. Then `L^v - L^w` takes
   no value in `(M', M)`. It equals `M` on the cell, for `v`, of a site attaining `M`, and is at
   most `M'` on the cell, for `w`, of a site attaining `M'`. Both cells are nonempty, since at a
   maximiser every cell has volume at least its positive target mass. This contradicts the
   intermediate value theorem.

## Main statements

* `Posture.Laguerre.envelope_midpoint`: the envelope of the midpoint of two maximisers is the
  average of their envelopes.
* `Posture.Laguerre.exists_mem_cell_inter_of_isMaxOn`: two maximisers have a common owner at
  every point.
* `Posture.Laguerre.exists_eq_add_const_of_isMaxOn`: two maximisers differ by a constant.
* `Posture.Laguerre.smul_eq_of_isMaxOn`: every maximiser is invariant under an action that
  preserves the costs, the measure and the target masses.

## References

* T. Staudt, S. Hundrieser, A. Munk, *On the uniqueness of Kantorovich potentials*, SIAM J. Math.
  Anal. 57 (2025), 1452–1482, Example 3.
-/

open MeasureTheory Set Filter

namespace Posture.Laguerre

variable {X A : Type*} [Fintype A] [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ} {m : A → ℝ}
  {v w : A → ℝ}

/-- The pairing with the target masses is linear in the weights. -/
theorem sum_mul_midpoint (v w : A → ℝ) :
    ∑ a, m a * ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) a =
      (1 / 2) * ∑ a, m a * v a + (1 / 2) * ∑ a, m a * w a := by
  simp only [Finset.mul_sum, ← Finset.sum_add_distrib, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact Finset.sum_congr rfl fun a _ ↦ by ring

/-- At the midpoint of two maximisers, the envelope is the average of their envelopes almost
everywhere: concavity gives `≥` at every point, and maximality gives `≤` after integration. -/
theorem envelope_midpoint_ae (hc : ∀ a, Continuous (c a)) (hv : IsMaxOn (dual μ c m) univ v)
    (hw : IsMaxOn (dual μ c m) univ w) :
    (fun x ↦ (1 / 2 : ℝ) * envelope c v x + (1 / 2 : ℝ) * envelope c w x) =ᵐ[μ]
      envelope c ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) := by
  have hle (x : X) : (1 / 2 : ℝ) * envelope c v x + (1 / 2 : ℝ) * envelope c w x ≤
      envelope c ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) x :=
    (concaveOn_envelope (c := c) x).2 (mem_univ v) (mem_univ w) (by norm_num) (by norm_num)
      (by norm_num)
  have hv' := (integrable_envelope (μ := μ) hc v).const_mul (1 / 2 : ℝ)
  have hw' := (integrable_envelope (μ := μ) hc w).const_mul (1 / 2 : ℝ)
  have hu := integrable_envelope (μ := μ) hc ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w)
  refine (integral_eq_iff_of_ae_le (hv'.add hw') hu (Eventually.of_forall hle)).1
    (le_antisymm (integral_mono (hv'.add hw') hu hle) ?_)
  have h1 := isMaxOn_iff.1 hv ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) (mem_univ _)
  have h2 := isMaxOn_iff.1 hw ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) (mem_univ _)
  rw [integral_add' hv' hw', integral_const_mul, integral_const_mul]
  simp only [dual, sum_mul_midpoint] at h1 h2
  linarith

/-- **First step.** With full support, the envelope at the midpoint of two maximisers is the
average of their envelopes at every point. -/
theorem envelope_midpoint [μ.IsOpenPosMeasure] (hc : ∀ a, Continuous (c a))
    (hv : IsMaxOn (dual μ c m) univ v) (hw : IsMaxOn (dual μ c m) univ w) (x : X) :
    envelope c ((1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) x =
      (1 / 2 : ℝ) * envelope c v x + (1 / 2 : ℝ) * envelope c w x :=
  (congrFun (Measure.eq_of_ae_eq (envelope_midpoint_ae hc hv hw)
    (((continuous_envelope hc).const_mul _).add ((continuous_envelope hc).const_mul _))
    (continuous_envelope hc)) x).symm

/-- **Second step.** With full support, two maximisers have a common owner at every point: a site
whose closed cells for both contain it. -/
theorem exists_mem_cell_inter_of_isMaxOn [Nonempty A] [μ.IsOpenPosMeasure]
    (hc : ∀ a, Continuous (c a)) (hv : IsMaxOn (dual μ c m) univ v)
    (hw : IsMaxOn (dual μ c m) univ w) (x : X) : ∃ a, x ∈ cell c v a ∩ cell c w a := by
  obtain ⟨a, ha⟩ := exists_eq_envelope (c := c) (v := (1 / 2 : ℝ) • v + (1 / 2 : ℝ) • w) x
  have hmid := envelope_midpoint hc hv hw x
  have h1 := envelope_le (c := c) (v := v) a x
  have h2 := envelope_le (c := c) (v := w) a x
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at ha
  exact ⟨a, mem_cell_iff_eq_envelope.2 (by linarith), mem_cell_iff_eq_envelope.2 (by linarith)⟩

variable [PreconnectedSpace X] [μ.IsOpenPosMeasure]

/-- **Uniqueness of the dual maximiser.** On a compact connected space with a finite measure of
full support, two maximisers of the dual functional differ by a constant, for continuous costs
and positive target masses. No hypothesis on ties is needed. This is Example 3 of Staudt,
Hundrieser and Munk, proved here by the steps of the comparison principle. -/
theorem exists_eq_add_const_of_isMaxOn (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a)
    (hv : IsMaxOn (dual μ c m) univ v) (hw : IsMaxOn (dual μ c m) univ w) :
    ∃ t : ℝ, v = fun a ↦ w a + t := by
  cases isEmpty_or_nonempty A
  · exact ⟨0, funext isEmptyElim⟩
  obtain ⟨a₀, ha₀⟩ := Finite.exists_max fun a ↦ v a - w a
  by_contra hne
  obtain ⟨b, hb⟩ := exists_sub_lt_of_ne ha₀ hne
  obtain ⟨b₀, hb₀, hmax⟩ := exists_lt_forall_le_of_lt (g := fun a ↦ v a - w a) hb
  have hg : Continuous fun x ↦ envelope c v x - envelope c w x :=
    (continuous_envelope hc).sub (continuous_envelope hc)
  obtain ⟨x₁, hx₁⟩ := nonempty_cell_of_pos ((hm a₀).trans_le (le_cellVolumes_of_isMaxOn hc hv a₀))
  obtain ⟨x₂, hx₂⟩ := nonempty_cell_of_pos ((hm b₀).trans_le (le_cellVolumes_of_isMaxOn hc hw b₀))
  obtain ⟨x, hx₃, hx₄⟩ := exists_mem_Ioo_of_preconnected hg hb₀
    (envelope_sub_envelope_eq_of_mem_cell ha₀ hx₁).ge (envelope_sub_envelope_le_of_mem_cell hx₂)
  obtain ⟨a, hav, haw⟩ := exists_mem_cell_inter_of_isMaxOn hc hv hw x
  have hx : envelope c v x - envelope c w x = v a - w a := by
    rw [envelope_eq_of_mem_cell hav, envelope_eq_of_mem_cell haw]
    ring
  rcases (ha₀ a).lt_or_eq with h | h
  · linarith [hmax a h, hx ▸ hx₃]
  · linarith [hx ▸ hx₄]

variable {G : Type*} [Group G] [MulAction G A] [MulAction G X] [MeasurableConstSMul G X]
  [SMulInvariantMeasure G X μ]

/-- **Symmetry of the maximiser.** Let a group act on the sites and measurably on the space,
preserving the costs, the measure and the target masses. Then every maximiser of the dual
functional is invariant. The group need not be finite: the translate of a maximiser is a
maximiser, hence differs from it by a constant, and the constant is zero because translation
permutes the weights. -/
theorem smul_eq_of_isMaxOn (hc : ∀ a, Continuous (c a))
    (hcG : ∀ (g : G) (a : A) (x : X), c (g • a) (g • x) = c a x)
    (hmG : ∀ (g : G) (a : A), m (g • a) = m a) (hm : ∀ a, 0 < m a)
    (hv : IsMaxOn (dual μ c m) univ v) (g : G) (a : A) : v (g • a) = v a := by
  have hvg : IsMaxOn (dual μ c m) univ fun a ↦ v (g⁻¹ • a) :=
    isMaxOn_iff.2 fun u hu ↦ by rw [dual_smul hcG hmG]; exact isMaxOn_iff.1 hv u hu
  obtain ⟨t, ht⟩ := exists_eq_add_const_of_isMaxOn hc hm hvg hv
  have h1 : ∑ b, v (g⁻¹ • b) = ∑ b, v b :=
    Fintype.sum_equiv (MulAction.toPerm g⁻¹) _ _ fun _ ↦ rfl
  have h2 : ∑ b, v (g⁻¹ • b) = ∑ b, v b + Fintype.card A * t := by
    rw [Finset.sum_congr rfl fun b _ ↦ congrFun ht b, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul]
  have hA : (0 : ℝ) < Fintype.card A := Nat.cast_pos.2 (Fintype.card_pos_iff.2 ⟨a⟩)
  have ht0 : t = 0 := (mul_eq_zero.1 (by linarith : (Fintype.card A : ℝ) * t = 0)).resolve_left
    hA.ne'
  have := congrFun ht (g • a)
  simp only [inv_smul_smul, ht0, add_zero] at this
  exact this.symm

end Posture.Laguerre
