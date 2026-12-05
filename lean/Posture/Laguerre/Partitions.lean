import Posture.Laguerre.Uniqueness

/-!
# Optimal partitions and null ties

Null level sets of cost differences give null cell overlaps for every weight vector. On a
compact source, they therefore give a dual maximiser with the prescribed positive cell
volumes. No symmetry is used.

With ties, a disjoint measurable partition subordinate to the closed cells still certifies
dual maximality. It does not identify the volumes of the overlapping closed cells with the
assigned masses. On a connected source of full support with positive target masses,
positive-volume ties at one dual maximiser persist at every maximiser, by uniqueness
modulo constants.

These statements concern an abstract source. The geometric assertions about slopes, bases
and covering involutions that an application needs are not formalised.
-/

open MeasureTheory Set Filter Function

namespace Posture.Laguerre

variable {X A : Type*}

/-- Null level sets of every pairwise cost difference give null ties for every weight vector.
Neither finiteness of the site set nor regularity of the costs is needed for this implication. -/
theorem nullTies_of_measure_levelSet_eq_zero [MeasurableSpace X] {μ : Measure X}
    {c : A → X → ℝ} (h : Pairwise fun a b ↦ ∀ s : ℝ, μ {x | c a x - c b x = s} = 0)
    (v : A → ℝ) : NullTies μ c v := by
  intro a b hab
  refine measure_mono_null (fun x hx ↦ ?_) (h hab (v b - v a))
  have heq := add_eq_add_of_mem_cell_inter hx
  change c a x - c b x = v b - v a
  linarith

section Compact

variable [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X]
  [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ] {c : A → X → ℝ}
  {m f v : A → ℝ}

/-- On a subset of one cell for `f`, the change of envelope is bounded by that site's change
of weight. The statement also applies to a piece assigned inside an overlapping closed cell. -/
theorem setIntegral_envelope_sub_le_of_subset_cell [Finite A] (hc : ∀ a, Continuous (c a))
    {a : A} {E : Set X} (hE : MeasurableSet E) (hsub : E ⊆ cell c f a) :
    ∫ x in E, (envelope c v x - envelope c f x) ∂μ ≤ μ.real E * (v a - f a) := by
  let : Nonempty A := ⟨a⟩
  simpa only [Pi.sub_apply, setIntegral_const, smul_eq_mul] using
    setIntegral_mono_on
      ((integrable_envelope (μ := μ) hc v).sub (integrable_envelope hc f)).integrableOn
      (integrable_const (v a - f a)).integrableOn hE
      (fun x hx ↦ envelope_sub_envelope_le_of_mem_cell (hsub hx))

/-- Integrating over disjoint assigned pieces bounds the change of the envelope integral.
Only the pieces must be disjoint; the closed Laguerre cells may have positive-volume overlaps. -/
theorem integral_envelope_sub_le_of_partition [Fintype A] (hc : ∀ a, Continuous (c a))
    {E : A → Set X} (hE : ∀ a, MeasurableSet (E a))
    (hdisj : Pairwise (Disjoint on E)) (hcov : ⋃ a, E a = univ)
    (hsub : ∀ a, E a ⊆ cell c f a) :
    (∫ x, envelope c v x ∂μ) - ∫ x, envelope c f x ∂μ ≤
      ∑ a, μ.real (E a) * (v a - f a) := by
  rw [← integral_sub (integrable_envelope hc v) (integrable_envelope hc f)]
  rw [← setIntegral_univ, ← hcov,
    integral_iUnion_fintype (f := fun x ↦ envelope c v x - envelope c f x) hE hdisj
    (fun _ ↦ ((integrable_envelope (μ := μ) hc v).sub (integrable_envelope hc f)).integrableOn)]
  exact Finset.sum_le_sum fun a _ ↦ setIntegral_envelope_sub_le_of_subset_cell hc (hE a) (hsub a)

/-- **Partition certificate for dual maximality.** A measurable partition of the prescribed
masses, subordinate to the closed cells of `f`, proves that `f` maximises the dual. This
requires neither null ties, connectedness nor strictly positive target masses. -/
theorem isMaxOn_dual_of_partition [Fintype A] (hc : ∀ a, Continuous (c a)) {E : A → Set X}
    (hE : ∀ a, MeasurableSet (E a)) (hdisj : Pairwise (Disjoint on E))
    (hcov : ⋃ a, E a = univ) (hsub : ∀ a, E a ⊆ cell c f a)
    (hmass : ∀ a, μ.real (E a) = m a) : IsMaxOn (dual μ c m) univ f := by
  refine isMaxOn_iff.2 fun v _ ↦ ?_
  have h := integral_envelope_sub_le_of_partition (μ := μ) (v := v) hc hE hdisj hcov hsub
  simp only [hmass, mul_sub, Finset.sum_sub_distrib] at h
  unfold dual
  linarith

/-- **Existence with exact cell volumes from null level sets.** Positive target masses summing
to the total source mass are realised by a dual maximiser whenever pairwise cost differences
have null level sets. No symmetry, connectedness or full-support hypothesis is needed. -/
theorem exists_cellVolumes_eq_of_measure_levelSet_eq_zero [Fintype A] [Nonempty A]
    (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a) (hsum : ∑ a, m a = μ.real univ)
    (h : Pairwise fun a b ↦ ∀ s : ℝ, μ {x | c a x - c b x = s} = 0) :
    ∃ v : A → ℝ, IsMaxOn (dual μ c m) univ v ∧ ∀ a, cellVolumes μ c v a = m a := by
  obtain ⟨v, hv⟩ := exists_isMaxOn_dual hc hm hsum
  exact ⟨v, hv, cellVolumes_eq_of_isMaxOn hc hsum hv (nullTies_of_measure_levelSet_eq_zero h v)⟩

/-- On a connected source of full support and with positive targets, ties at one maximiser
cannot be removed by choosing another maximiser: their closed cells agree modulo gauge. -/
theorem not_nullTies_of_isMaxOn [Fintype A] [PreconnectedSpace X] [μ.IsOpenPosMeasure]
    (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a)
    (hf : IsMaxOn (dual μ c m) univ f) (htie : ¬ NullTies μ c f)
    (hv : IsMaxOn (dual μ c m) univ v) : ¬ NullTies μ c v := by
  obtain ⟨t, ht⟩ := exists_eq_add_const_of_isMaxOn hc hm hv hf
  simpa only [ht, NullTies, cell_add_const] using htie

end Compact

end Posture.Laguerre
