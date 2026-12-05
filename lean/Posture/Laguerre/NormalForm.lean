import Posture.Laguerre.Barriers
import Posture.Laguerre.Partitions

/-!
# Normal-form controls for flat cost classes

On each source face, a normal form selects one label in every flat cost class.
Strict control inequalities exclude nonfixed owners. Pairwise level-nullity
between the fixed labels then gives null overlaps. Two explicit volume barriers
certify these strict controls at an optimizer of the original costs.

The CICY monomial map, the affine face calculation and the natural source
measure are geometric/combinatorial inputs. This file formalizes their
measure-theoretic consequences, not the all-degree strict inequalities.
-/

open MeasureTheory Set

namespace Posture.Laguerre

variable {X A I : Type*} [MeasurableSpace X] {μ : Measure X}
  {c : A → X → ℝ} {v : A → ℝ} {S : I → Set X} {N : I → A → A}

/-- Fixed owners on an almost-everywhere face cover give null overlaps when
different fixed labels have null pairwise levels on each face. -/
theorem nullTies_of_normalForm_owners [Countable I]
    (hcover : μ (⋃ i, S i)ᶜ = 0)
    (hlevel : ∀ i a b, a ≠ b → N i a = a → N i b = b →
      ∀ t : ℝ, μ (S i ∩ {x | c a x - c b x = t}) = 0)
    (howner : ∀ i a x, x ∈ S i → x ∈ cell c v a → N i a = a) :
    NullTies μ c v := by
  intro a b hab
  have hface : ∀ i, μ (S i ∩ (cell c v a ∩ cell c v b)) = 0 := by
    intro i
    by_contra hne
    obtain ⟨x, hx⟩ := nonempty_of_measure_ne_zero hne
    have hz := hlevel i a b hab (howner i a x hx.1 hx.2.1)
      (howner i b x hx.1 hx.2.2) (v b - v a)
    apply hne
    refine measure_mono_null ?_ hz
    intro y hy
    refine ⟨hy.1, ?_⟩
    change c a y - c b y = v b - v a
    linarith [add_eq_add_of_mem_cell_inter hy.2]
  refine measure_mono_null ?_ (measure_union_null hcover (measure_iUnion_null hface))
  intro x hx
  by_cases h : x ∈ ⋃ i, S i
  · obtain ⟨i, hi⟩ := mem_iUnion.mp h
    exact Or.inr (mem_iUnion.mpr ⟨i, hi, hx⟩)
  · exact Or.inl h

omit [MeasurableSpace X] in
/-- A strict normal-form price control excludes every nonfixed owner from
its source face. No optimality or measure hypothesis is used. -/
theorem normalForm_eq_of_mem_cell {h : I → A → ℝ}
    (hflat : ∀ i a x, x ∈ S i → c a x - c (N i a) x = h i a)
    (hstrict : ∀ i a, N i a ≠ a → v (N i a) - v a < h i a)
    {i : I} {a : A} {x : X} (hx : x ∈ S i) (hcell : x ∈ cell c v a) :
    N i a = a := by
  by_contra hne
  linarith [hflat i a x hx, hstrict i a hne, hcell (N i a)]

/-- The strict-control chamber consists entirely of weight vectors with
null overlaps, including vectors which are not dual maximizers. -/
theorem nullTies_of_strictNormalForm [Countable I] {h : I → A → ℝ}
    (hcover : μ (⋃ i, S i)ᶜ = 0)
    (hlevel : ∀ i a b, a ≠ b → N i a = a → N i b = b →
      ∀ t : ℝ, μ (S i ∩ {x | c a x - c b x = t}) = 0)
    (hflat : ∀ i a x, x ∈ S i → c a x - c (N i a) x = h i a)
    (hstrict : ∀ i a, N i a ≠ a → v (N i a) - v a < h i a) :
    NullTies μ c v := by
  exact nullTies_of_normalForm_owners hcover hlevel
    (fun i a x hx hc ↦ normalForm_eq_of_mem_cell hflat hstrict hx hc)

/-- Separating every control across a weight enclosure certifies null ties
for the original costs throughout that enclosure. -/
theorem nullTies_of_normalForm_bounds [Countable I] {h : I → A → ℝ} {l u : A → ℝ}
    (hcover : μ (⋃ i, S i)ᶜ = 0)
    (hlevel : ∀ i a b, a ≠ b → N i a = a → N i b = b →
      ∀ t : ℝ, μ (S i ∩ {x | c a x - c b x = t}) = 0)
    (hflat : ∀ i a x, x ∈ S i → c a x - c (N i a) x = h i a)
    (hl : l ≤ v) (hu : v ≤ u)
    (hsep : ∀ i a, N i a ≠ a → u (N i a) - l a < h i a) :
    NullTies μ c v := by
  apply nullTies_of_strictNormalForm hcover hlevel hflat
  intro i a hne
  linarith [hsep i a hne, hl a, hu (N i a)]

/-- A control whose cell has nonzero measure must have a strict exposed
weight gap whenever distinct cells have null overlaps. -/
theorem weight_sub_lt_of_nullTies_of_exposedControl {a δ : A} {t : ℝ}
    (hne : δ ≠ a) (hnull : NullTies μ c v) (hpos : μ (cell c v δ) ≠ 0)
    (hcost : ∀ x, c a x - c δ x ≤ t) : v δ - v a < t := by
  by_contra h
  apply hpos
  refine measure_mono_null ?_ (hnull hne)
  intro x hx
  refine ⟨hx, ?_⟩
  intro b
  linarith [hcost x, hx b, le_of_not_gt h]

section Compact

variable [Fintype A] [TopologicalSpace X] [CompactSpace X]
  [OpensMeasurableSpace X] [IsFiniteMeasure μ]
  {m l u : A → ℝ} {a₀ : A}

/-- At a positive-target optimizer, null ties imply every globally
exposed normal-form control is strict. -/
theorem strictNormalForm_of_nullTies_of_isMaxOn {h : I → A → ℝ}
    (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a)
    (hv : IsMaxOn (dual μ c m) univ v) (hnull : NullTies μ c v)
    (hcost : ∀ i a x, c a x - c (N i a) x ≤ h i a) :
    ∀ i a, N i a ≠ a → v (N i a) - v a < h i a := by
  intro i a hne
  have hpos : 0 < μ.real (cell c v (N i a)) :=
    (hm (N i a)).trans_le (le_cellVolumes_of_isMaxOn hc hv (N i a))
  exact weight_sub_lt_of_nullTies_of_exposedControl hne hnull
    ((measureReal_ne_zero_iff (by finiteness)).1 hpos.ne') (hcost i a)

/-- The abstract normal-form criterion is an equivalence at positive-target
optimizers. All CICY face and cost identities remain explicit hypotheses. -/
theorem nullTies_iff_strictNormalForm_of_isMaxOn [Countable I] {h : I → A → ℝ}
    (hc : ∀ a, Continuous (c a)) (hm : ∀ a, 0 < m a)
    (hv : IsMaxOn (dual μ c m) univ v)
    (hcover : μ (⋃ i, S i)ᶜ = 0)
    (hlevel : ∀ i a b, a ≠ b → N i a = a → N i b = b →
      ∀ t : ℝ, μ (S i ∩ {x | c a x - c b x = t}) = 0)
    (hflat : ∀ i a x, x ∈ S i → c a x - c (N i a) x = h i a)
    (hcost : ∀ i a x, c a x - c (N i a) x ≤ h i a) :
    NullTies μ c v ↔ ∀ i a, N i a ≠ a → v (N i a) - v a < h i a := by
  exact ⟨fun hnull ↦ strictNormalForm_of_nullTies_of_isMaxOn hc hm hv hnull hcost,
    nullTies_of_strictNormalForm hcover hlevel hflat⟩

/-- Two exact volume barriers and the normal-form price separations
certify null overlaps at every anchored optimizer of the original costs. -/
theorem nullTies_of_isMaxOn_of_normalForm_volume_barriers [Countable I]
    {h : I → A → ℝ} (hc : ∀ a, Continuous (c a))
    (hv : IsMaxOn (dual μ c m) univ v)
    (hcover : μ (⋃ i, S i)ᶜ = 0)
    (hlevel : ∀ i a b, a ≠ b → N i a = a → N i b = b →
      ∀ t : ℝ, μ (S i ∩ {x | c a x - c b x = t}) = 0)
    (hflat : ∀ i a x, x ∈ S i → c a x - c (N i a) x = h i a)
    (hjl : l a₀ = v a₀) (hju : v a₀ = u a₀)
    (hl : ∀ a, a ≠ a₀ → m a < μ.real (uniqueCell c l a))
    (hu : ∀ a, a ≠ a₀ → cellVolumes μ c u a < m a)
    (hsep : ∀ i a, N i a ≠ a → u (N i a) - l a < h i a) :
    NullTies μ c v := by
  obtain ⟨hlv, hvu⟩ := bounds_of_isMaxOn_of_volume_barriers hc hv hjl hju hl hu
  exact nullTies_of_normalForm_bounds hcover hlevel hflat hlv hvu hsep

end Compact

end Posture.Laguerre
