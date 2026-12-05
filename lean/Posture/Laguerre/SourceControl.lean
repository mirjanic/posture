import Posture.Laguerre.Comparison
import Posture.Laguerre.SourceExpansion

/-!
# Excluding a recipient by an exposed source control

A pair whose prices are flat on a source face need not itself be globally
ordered. A third, controlling site can exclude ownership by one member of the
pair. The control site's activity gives a weak intercept inequality; an
expanding-source certificate at equality makes it strict.

This is the general mechanism used by the rank-two CICY degree-one proof.
No symmetry, affine source structure or null-overlap hypothesis is assumed.
-/

open MeasureTheory Set

namespace Posture.Laguerre

variable {X A : Type*} [Fintype A] [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
  {c : A → X → ℝ} {m v : A → ℝ} {a b : A} {t γ : ℝ}

/-- A globally exposed control has a strict weight gap at an optimizer when its
equality case admits a source expansion exceeding the recipient's target. -/
theorem weight_sub_lt_of_isMaxOn_of_sourceControl (hc : ∀ i, Continuous (c i))
    (hv : IsMaxOn (dual μ c m) univ v) (hma : 0 < m a) (hγ : 0 ≤ γ)
    (hcapacity : m b < γ * m a) (hcost : ∀ x, t ≤ c a x - c b x)
    (hexpand : v a - v b = -t → HasSourceExpansion μ c v a b γ) :
    v a - v b < -t := by
  have hvol := le_cellVolumes_of_isMaxOn hc hv a
  obtain ⟨x, hx⟩ := nonempty_cell_of_pos (hma.trans_le hvol)
  have hweak : v a - v b ≤ -t := by
    have howner := hx b
    have hbound := hcost x
    linarith
  have hne : v a - v b ≠ -t := fun h =>
    not_hasSourceExpansion_of_isMaxOn hc hv hγ hcapacity (hexpand h)
  exact lt_of_le_of_ne hweak hne

/-- On the exposed locus, the control's price strictly undercuts the recipient.
The expansion is needed only at the potential equality of their weights. -/
theorem cost_add_weight_lt_of_isMaxOn_of_sourceControl
    (hc : ∀ i, Continuous (c i)) (hv : IsMaxOn (dual μ c m) univ v)
    (hma : 0 < m a) (hγ : 0 ≤ γ) (hcapacity : m b < γ * m a)
    (hcost : ∀ x, t ≤ c a x - c b x)
    (hexpand : v a - v b = -t → HasSourceExpansion μ c v a b γ)
    {x : X} (hflat : c a x - c b x = t) :
    c a x + v a < c b x + v b := by
  have hgap := weight_sub_lt_of_isMaxOn_of_sourceControl hc hv hma hγ hcapacity
    hcost hexpand
  linarith

/-- An exposed source set has no recipient ownership. This also excludes any
overlap with the recipient on that set, even for a mixed-sign pair that cannot
itself trap a whole cell. -/
theorem disjoint_cell_of_isMaxOn_of_sourceControl
    (hc : ∀ i, Continuous (c i)) (hv : IsMaxOn (dual μ c m) univ v)
    (hma : 0 < m a) (hγ : 0 ≤ γ) (hcapacity : m b < γ * m a)
    (hcost : ∀ x, t ≤ c a x - c b x)
    (hexpand : v a - v b = -t → HasSourceExpansion μ c v a b γ)
    {S : Set X} (hflat : ∀ x ∈ S, c a x - c b x = t) :
    Disjoint S (cell c v b) := by
  refine disjoint_left.2 ?_
  intro x hx howner
  have hstrict := cost_add_weight_lt_of_isMaxOn_of_sourceControl hc hv hma hγ
    hcapacity hcost hexpand (hflat x hx)
  exact not_le_of_gt hstrict (howner a)

end Posture.Laguerre
