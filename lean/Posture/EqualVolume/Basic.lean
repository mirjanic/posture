import Posture.EqualVolume.FacetRule
import Posture.Laguerre.Comparison
import Posture.Laguerre.Dual

/-!
# Existence and uniqueness of the equal-volume weights

We seek weights `f` on the allowed sites whose closed Laguerre cells all have the same volume
`ν(B)/N` (equation (2.5) of the paper). A symmetric maximiser of the dual functional `𝓔` exists,
and it solves the problem (Proposition 2.2). Any weights whose cells all have volume at least
`ν(B)/N` agree with a solution up to a constant (Proposition 2.3). So the solution is unique
up to constants, its cells meet in null sets, and the maximisers of `𝓔` are exactly the
solutions (Theorem 2.4). Normalised by `min f = 0`, the solution is invariant under coordinate
permutations (equation (2.14)).

## Main definitions

* `Posture.IsEqualVolume ν f`: `f` solves the equal-volume problem.
* `Posture.dualE ν`: the dual functional `𝓔` of (2.8).
* `Posture.eqVolWeights ν`: the solution normalised by `min f = 0`.

## Main statements

* `Posture.exists_isSymmetric_isMaxOn_dualE`,
  `Posture.Site.IsSymmetric.isEqualVolume_of_isMaxOn`: Proposition 2.2.
* `Posture.IsEqualVolume.exists_eq_add_const_of_le`: Proposition 2.3.
* `Posture.exists_isEqualVolume`, `Posture.IsEqualVolume.exists_eq_add_const`,
  `Posture.isEqualVolume_iff_isMaxOn_dualE`, `Posture.IsEqualVolume.nullTies`:
  Theorem 2.4.
* `Posture.isSymmetric_eqVolWeights`: (2.14).
-/

open MeasureTheory Set
open scoped ENNReal

namespace Posture

open SimplexBoundary

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {k : ℕ}

section Defs

variable (ν : Measure (SimplexBoundary ι))

/-- The weights `f` solve the equal-volume problem (equation (2.5) of the paper): every closed cell
has volume `ν(B)/N`, where `N` is the number of allowed sites. -/
def IsEqualVolume (f : Site ι k → ℝ) : Prop :=
  ∀ α, ν.real (lagCell f α) = ν.real univ / Fintype.card (Site ι k)

/-- The concave dual functional `𝓔(v) = ∫_B L^v dν - (ν(B)/N) ∑_γ v_γ`
(equation (2.8) of the paper), for the source `ν` and the target giving mass `ν(B)/N` to
each site. -/
noncomputable def dualE (v : Site ι k → ℝ) : ℝ :=
  Laguerre.dual ν cost (fun _ ↦ ν.real univ / Fintype.card (Site ι k)) v

/-- The equal-volume weights normalised by `min f = 0` (Theorem 2.4 of the paper). This is the
junk value `0` if no normalised solution exists. -/
noncomputable def eqVolWeights : Site ι k → ℝ := by
  classical
  exact if h : ∃ f : Site ι k → ℝ, IsEqualVolume ν f ∧ (∀ α, 0 ≤ f α) ∧ ∃ α, f α = 0
    then h.choose else 0

end Defs

section Normalisation

variable {ν : Measure (SimplexBoundary ι)}

/-- Adding a constant to a solution gives a solution. -/
theorem IsEqualVolume.add_const {f : Site ι k → ℝ} (hf : IsEqualVolume ν f) (t : ℝ) :
    IsEqualVolume ν fun α ↦ f α + t := fun α ↦ by
  rw [lagCell_add_const]
  exact hf α

/-- Rescaling the measure does not change the equal-volume problem: the prescribed volume
`ν(B)/N` scales with `ν` (the remark after (2.5) in the paper). -/
theorem isEqualVolume_smul_iff {c : ℝ≥0∞} (hc₀ : c ≠ 0) (hc : c ≠ ∞) {f : Site ι k → ℝ} :
    IsEqualVolume (c • ν) f ↔ IsEqualVolume ν f := by
  simp only [IsEqualVolume, measureReal_ennreal_smul_apply, mul_div_assoc,
    mul_right_inj' (ENNReal.toReal_ne_zero.2 ⟨hc₀, hc⟩)]

/-- The target volumes `ν(B)/N` add up to `ν(B)`. -/
theorem sum_targetVolume [Nonempty (Site ι k)] :
    ∑ _α : Site ι k, ν.real univ / Fintype.card (Site ι k) = ν.real univ := by
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel₀ _ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- Two normalised weight vectors that differ by a constant are equal. -/
theorem eq_of_eq_add_const_of_min {f g : Site ι k → ℝ} {t : ℝ} (hg : g = fun α ↦ f α + t)
    (hf : (∀ α, 0 ≤ f α) ∧ ∃ α, f α = 0) (hg' : (∀ α, 0 ≤ g α) ∧ ∃ α, g α = 0) : g = f := by
  obtain ⟨α, hα⟩ := hf.2
  obtain ⟨β, hβ⟩ := hg'.2
  have h1 : 0 ≤ t := by simpa [hg, hα] using hg'.1 α
  have h2 : t ≤ 0 := by have := hf.1 β; simp only [hg] at hβ; linarith
  rw [hg, le_antisymm h2 h1]
  simp

end Normalisation

variable {ν : Measure (SimplexBoundary ι)} [Fact (3 ≤ Fintype.card ι)] [IsFiniteMeasure ν]

/-- The cells of a solution meet in null sets: their volumes `ν(B)/N` add up to `ν(B)`
(Theorem 2.4 of the paper). -/
theorem IsEqualVolume.nullTies {f : Site ι k → ℝ} (hf : IsEqualVolume ν f) :
    Laguerre.NullTies ν cost f :=
  Laguerre.nullTies_of_sum_cellVolumes_le continuous_cost
    ((Finset.sum_congr rfl fun a _ ↦ hf a).trans sum_targetVolume).le

/-- If `ν(B) > 0`, the target volume `ν(B)/N` is positive. -/
theorem targetVolume_pos (h : ν univ ≠ 0) : 0 < ν.real univ / Fintype.card (Site ι k) :=
  div_pos (ENNReal.toReal_pos h (measure_ne_top ν univ))
    (Nat.cast_pos.2 Fintype.card_pos)

section Comparison

variable [ν.IsOpenPosMeasure]

/-- **Comparison** (Proposition 2.3 of the paper). Let `f` solve the equal-volume problem, and
let every closed cell of `v` have volume at least `ν(B)/N`. Then `v - f` is constant. No
symmetry of `v` is assumed. -/
theorem IsEqualVolume.exists_eq_add_const_of_le {f v : Site ι k → ℝ} (hf : IsEqualVolume ν f)
    (hv : ∀ α, ν.real univ / Fintype.card (Site ι k) ≤ ν.real (lagCell v α)) :
    ∃ t : ℝ, v = fun α ↦ f α + t :=
  Laguerre.exists_eq_add_const_of_le_cellVolumes continuous_cost
    (fun _ ↦ targetVolume_pos (isOpen_univ.measure_ne_zero ν univ_nonempty)) hf hv

/-- Solutions of the equal-volume problem are unique up to constants (Theorem 2.4 of the
paper). -/
theorem IsEqualVolume.exists_eq_add_const {f g : Site ι k → ℝ} (hf : IsEqualVolume ν f)
    (hg : IsEqualVolume ν g) : ∃ t : ℝ, g = fun α ↦ f α + t :=
  hf.exists_eq_add_const_of_le fun α ↦ (hg α).ge

end Comparison

/-- If the target masses add up to the total mass, adding a constant to the weights does not
change the dual functional. -/
theorem dualE_add_const (v : Site ι k → ℝ) (t : ℝ) :
    dualE ν (fun α ↦ v α + t) = dualE ν v :=
  Laguerre.dual_add_const continuous_cost sum_targetVolume v t

section Existence

variable [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν]

/-- **Existence** (Proposition 2.2 of the paper, first part). The dual functional has a
symmetric maximiser. -/
theorem exists_isSymmetric_isMaxOn_dualE :
    ∃ f : Site ι k → ℝ, Site.IsSymmetric f ∧ IsMaxOn (dualE ν) univ f := by
  rcases eq_or_ne (ν univ) 0 with h0 | h0
  · obtain rfl := Measure.measure_univ_eq_zero.1 h0
    exact ⟨0, fun _ _ ↦ rfl, isMaxOn_iff.2 fun _ _ ↦ by simp [dualE, Laguerre.dual]⟩
  obtain ⟨f, hsym, hmax⟩ := Laguerre.exists_isMaxOn_dual_of_smul_invariant (G := Equiv.Perm ι)
    continuous_cost cost_smul (fun _ _ ↦ rfl) (fun _ ↦ targetVolume_pos h0) sum_targetVolume
  exact ⟨f, hsym, hmax⟩

variable [FacetHyperplaneNull ν]

omit [SMulInvariantMeasure (Equiv.Perm ι) (SimplexBoundary ι) ν] in
/-- **Existence** (Proposition 2.2 of the paper, second part). Every symmetric maximiser of the
dual functional solves the equal-volume problem: its cells have volume at least `ν(B)/N`
(equation (2.9)) and meet in null sets (the facet rule (iii)). -/
theorem Site.IsSymmetric.isEqualVolume_of_isMaxOn {f : Site ι k → ℝ} (hf : Site.IsSymmetric f)
    (hmax : IsMaxOn (dualE ν) univ f) : IsEqualVolume ν f :=
  Laguerre.cellVolumes_eq_of_isMaxOn continuous_cost sum_targetVolume hmax hf.nullTies

/-- The equal-volume problem has a solution (Theorem 2.4 of the paper). -/
theorem exists_isEqualVolume : ∃ f : Site ι k → ℝ, IsEqualVolume ν f :=
  let ⟨f, hs, hm⟩ := exists_isSymmetric_isMaxOn_dualE (ν := ν) (k := k)
  ⟨f, hs.isEqualVolume_of_isMaxOn hm⟩

/-- The equal-volume problem has a solution with minimum `0`. -/
theorem exists_isEqualVolume_normalised :
    ∃ f : Site ι k → ℝ, IsEqualVolume ν f ∧ (∀ α, 0 ≤ f α) ∧ ∃ α, f α = 0 := by
  obtain ⟨f, hf⟩ := exists_isEqualVolume (ν := ν) (k := k)
  obtain ⟨α₀, hα₀⟩ := Finite.exists_min f
  exact ⟨fun α ↦ f α + -f α₀, hf.add_const _, fun α ↦ by linarith [hα₀ α], α₀, by ring⟩

/-- The defining property of the normalised weights. -/
theorem eqVolWeights_spec :
    IsEqualVolume ν (eqVolWeights (k := k) ν) ∧ (∀ α, 0 ≤ eqVolWeights (k := k) ν α) ∧
      ∃ α, eqVolWeights (k := k) ν α = 0 := by
  unfold eqVolWeights
  rw [dite_eq_left exists_isEqualVolume_normalised]
  exact Classical.choose_spec exists_isEqualVolume_normalised

/-- The normalised weights solve the equal-volume problem. -/
theorem isEqualVolume_eqVolWeights : IsEqualVolume ν (eqVolWeights (k := k) ν) :=
  eqVolWeights_spec.1

/-- The normalised weights are nonnegative. -/
theorem eqVolWeights_nonneg (α : Site ι k) : 0 ≤ eqVolWeights ν α :=
  eqVolWeights_spec.2.1 α

/-- The normalised weights vanish at some site. -/
theorem exists_eqVolWeights_eq_zero : ∃ α : Site ι k, eqVolWeights ν α = 0 :=
  eqVolWeights_spec.2.2

omit [Fact (3 ≤ Fintype.card ι)] [IsFiniteMeasure ν] [FacetHyperplaneNull ν] in
/-- Permuting a solution gives a solution. -/
theorem IsEqualVolume.comp_smul {f : Site ι k → ℝ} (hf : IsEqualVolume ν f)
    (σ : Equiv.Perm ι) : IsEqualVolume ν fun β ↦ f (σ⁻¹ • β) := fun α ↦ by
  rw [← smul_inv_smul σ α, lagCell_smul, ← hf (σ⁻¹ • α), Set.image_smul]
  simp only [Measure.real, measure_smul]

variable [ν.IsOpenPosMeasure]

/-- The maximisers of the dual functional are exactly the solutions (Theorem 2.4 of the
paper). -/
theorem isEqualVolume_iff_isMaxOn_dualE {f : Site ι k → ℝ} :
    IsEqualVolume ν f ↔ IsMaxOn (dualE ν) univ f := by
  obtain ⟨f₀, hs, hmax⟩ := exists_isSymmetric_isMaxOn_dualE (ν := ν) (k := k)
  have hf₀ := hs.isEqualVolume_of_isMaxOn hmax
  constructor
  · intro hf
    obtain ⟨t, rfl⟩ := hf₀.exists_eq_add_const hf
    refine isMaxOn_iff.2 fun u _ ↦ ?_
    rw [dualE_add_const (ν := ν)]
    exact isMaxOn_iff.1 hmax u trivial
  · intro h
    obtain ⟨t, rfl⟩ := hf₀.exists_eq_add_const_of_le
      (Laguerre.le_cellVolumes_of_isMaxOn (μ := ν) continuous_cost h)
    exact hf₀.add_const t

/-- Every solution is the normalised solution plus a constant. -/
theorem IsEqualVolume.exists_eq_eqVolWeights_add {f : Site ι k → ℝ} (hf : IsEqualVolume ν f) :
    ∃ t : ℝ, f = fun α ↦ eqVolWeights ν α + t :=
  isEqualVolume_eqVolWeights.exists_eq_add_const hf

/-- The normalised solution is invariant under coordinate permutations
(equation (2.14) of the paper): `f_{σα} = f_α`. -/
theorem isSymmetric_eqVolWeights : Site.IsSymmetric (eqVolWeights (k := k) ν) := by
  intro σ α
  obtain ⟨hf, hnn, α₀, h0⟩ := eqVolWeights_spec (ν := ν) (k := k)
  obtain ⟨t, ht⟩ := hf.exists_eq_add_const (hf.comp_smul σ⁻¹)
  have := congr_fun (eq_of_eq_add_const_of_min ht ⟨hnn, α₀, h0⟩
    ⟨fun β ↦ hnn _, σ⁻¹ • α₀, by simpa using h0⟩) α
  simpa using this

end Existence

end Posture
