import Posture.Laguerre.Barriers
import Posture.Laguerre.MinPlusMatching
import Posture.Laguerre.Partitions

/-!
# Certifying a basis change by two volume barriers

Coefficient separation between a lower and an upper volume barrier proves
strict matching at every anchored good-cost dual maximizer. The resulting
original costs have exactly the same envelopes and closed cells. The
geometric costs and transition coefficients are inputs.
-/

open MeasureTheory Set

namespace Posture.Laguerre.MinPlus

variable {X A J : Type*} {R : A → J → Prop} {q : J → X → ℝ}
  {f l u : J → ℝ} {ℓ : A → J → ℝ}

/-- Separating coefficient prices across two enclosing vectors makes the
matching strict at every vector between them. -/
theorem strictMatching_of_bounds (π : A ≃ J) (hl : l ≤ f) (hu : f ≤ u)
    (hsep : ∀ a j, R a j → j ≠ π a →
      u j - ℓ a j < l (π a) - ℓ a (π a)) :
    ∀ a j, R a j → j ≠ π a → f j - ℓ a j < f (π a) - ℓ a (π a) := by
  intro a j hj hne
  linarith [hsep a j hj hne, hl (π a), hu j]

section Compact

variable [Finite A] [Fintype J] [Nonempty J]
  [TopologicalSpace X] [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  {μ : Measure X} [IsFiniteMeasure μ] {m : J → ℝ} {j₀ : J}

omit [Finite A] [Nonempty J] in
/-- Volume and coefficient inequalities at two given barriers certify the
strict matching without an error estimate for numerical optimal weights. -/
theorem strictMatching_of_isMaxOn_of_volume_barriers (π : A ≃ J)
    (hc : ∀ j, Continuous (q j)) (hf : IsMaxOn (dual μ q m) univ f)
    (hjl : l j₀ = f j₀) (hju : f j₀ = u j₀)
    (hl : ∀ j, j ≠ j₀ → m j < μ.real (uniqueCell q l j))
    (hu : ∀ j, j ≠ j₀ → cellVolumes μ q u j < m j)
    (hsep : ∀ a j, R a j → j ≠ π a →
      u j - ℓ a j < l (π a) - ℓ a (π a)) :
    ∀ a j, R a j → j ≠ π a → f j - ℓ a j < f (π a) - ℓ a (π a) := by
  obtain ⟨hlf, hfu⟩ := bounds_of_isMaxOn_of_volume_barriers hc hf hjl hju hl hu
  exact strictMatching_of_bounds π hlf hfu hsep

/-- A certified matching identifies the complete original and good envelopes. -/
theorem envelope_eq_of_isMaxOn_of_volume_barriers (π : A ≃ J)
    (hR : ∀ a, R a (π a))
    (hc : ∀ j, Continuous (q j)) (hf : IsMaxOn (dual μ q m) univ f)
    (hjl : l j₀ = f j₀) (hju : f j₀ = u j₀)
    (hl : ∀ j, j ≠ j₀ → m j < μ.real (uniqueCell q l j))
    (hu : ∀ j, j ≠ j₀ → cellVolumes μ q u j < m j)
    (hsep : ∀ a j, R a j → j ≠ π a →
      u j - ℓ a j < l (π a) - ℓ a (π a)) (x : X) :
    envelope (sparseCost R q ℓ) (rowWeight R f ℓ) x = envelope q f x := by
  exact envelope_eq_of_strictMatching π hR
    (strictMatching_of_isMaxOn_of_volume_barriers π hc hf hjl hju hl hu hsep) x

/-- A certified matching identifies every original closed cell exactly. -/
theorem cell_eq_of_isMaxOn_of_volume_barriers (π : A ≃ J)
    (hR : ∀ a, R a (π a))
    (hc : ∀ j, Continuous (q j)) (hf : IsMaxOn (dual μ q m) univ f)
    (hjl : l j₀ = f j₀) (hju : f j₀ = u j₀)
    (hl : ∀ j, j ≠ j₀ → m j < μ.real (uniqueCell q l j))
    (hu : ∀ j, j ≠ j₀ → cellVolumes μ q u j < m j)
    (hsep : ∀ a j, R a j → j ≠ π a →
      u j - ℓ a j < l (π a) - ℓ a (π a)) (a : A) :
    cell (sparseCost R q ℓ) (rowWeight R f ℓ) a = cell q f (π a) := by
  exact cell_eq_of_strictMatching π hR
    (strictMatching_of_isMaxOn_of_volume_barriers π hc hf hjl hju hl hu hsep) a

/-- An explicit two-barrier certificate supplies original cell volumes and
null overlaps. The good optimal weights remain the explicit source of the
original weights through `rowWeight`. No source symmetry is assumed. -/
theorem exists_cellVolumes_eq_of_volume_barriers (π : A ≃ J)
    (hR : ∀ a, R a (π a)) (hc : ∀ j, Continuous (q j))
    (hm : ∀ j, 0 < m j) (hsum : ∑ j, m j = μ.real univ)
    (hlevel : Pairwise fun i j ↦ ∀ t : ℝ, μ {x | q i x - q j x = t} = 0)
    (hanchor : l j₀ = u j₀)
    (hl : ∀ j, j ≠ j₀ → m j < μ.real (uniqueCell q l j))
    (hu : ∀ j, j ≠ j₀ → cellVolumes μ q u j < m j)
    (hsep : ∀ a j, R a j → j ≠ π a →
      u j - ℓ a j < l (π a) - ℓ a (π a)) :
    ∃ f : J → ℝ, IsMaxOn (dual μ q m) univ f ∧ f j₀ = l j₀ ∧
      (∀ a, cellVolumes μ (sparseCost R q ℓ) (rowWeight R f ℓ) a = m (π a)) ∧
      NullTies μ (sparseCost R q ℓ) (rowWeight R f ℓ) := by
  obtain ⟨f₀, hf₀, hvol₀⟩ := exists_cellVolumes_eq_of_measure_levelSet_eq_zero hc hm hsum hlevel
  let f₁ : J → ℝ := fun j ↦ f₀ j + (l j₀ - f₀ j₀)
  have hf₁ : IsMaxOn (dual μ q m) univ f₁ := isMaxOn_iff.2 fun w hw ↦
    (isMaxOn_iff.1 hf₀ w hw).trans_eq (dual_add_const hc hsum f₀ (l j₀ - f₀ j₀)).symm
  have hjl : l j₀ = f₁ j₀ := by
    change l j₀ = f₀ j₀ + (l j₀ - f₀ j₀)
    ring
  have hcells := cell_eq_of_isMaxOn_of_volume_barriers π hR hc hf₁ hjl
    (hjl.symm.trans hanchor) hl hu hsep
  refine ⟨f₁, hf₁, hjl.symm, ?_, ?_⟩
  · intro a
    simpa only [cellVolumes, hcells, f₁, cell_add_const] using hvol₀ (π a)
  · intro a b hab
    simpa only [hcells] using
      nullTies_of_measure_levelSet_eq_zero hlevel f₁ (fun h ↦ hab (π.injective h))

end Compact

end Posture.Laguerre.MinPlus
