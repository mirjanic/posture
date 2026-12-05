import Posture.Balanced.Rigidity
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Soft cells from section sizes: Lemma 4.1 in any basis

Lemma 4.1 of the paper turns the balanced equation into soft cells. Its only
inequality is Cauchy–Schwarz for the Gram matrix `G`: `|s_r|² ≤ G_rr · s†G⁻¹s`. Nothing in it
uses monomials, so it holds in any basis `s`. The soft cell of the site `r` is

  `a_r = |s_r|² / (G_rr · s†G⁻¹s)`,

the paper's `u_r R`. It is at most `1`, and at most `exp(-t (h^θ_r - 2ε))` wherever the sections
have their tropical sizes up to `e^{±tε}`, where `θ_r = (1/t) log G_rr`. The diagonal of the
balanced equation says that each `a_r` has mass `1/N`.

With these, upper and lower bounds on the section sizes give `SoftCells`, and
`tendsto_of_sizes` gives the limit of the Gram exponents from these bounds and equal-volume
weights.

## Main statements

* `Posture.Balanced.normSq_le_mul_re_dotProduct`: Cauchy–Schwarz for a Gram matrix.
* `Posture.Balanced.softCells_of_sizes`: soft cells from section sizes.
* `Posture.Balanced.tendsto_of_sizes`: the limit of the Gram exponents from section sizes.

## References

* P. Berglund, T. Hübsch, V. Jejjala, V. Mirjanić, C. Mishra, *Balanced metric potentials at
  the large complex structure limit*, Lemma 4.1.
-/

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

open Laguerre

section CauchySchwarz

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- **Cauchy–Schwarz for a Gram matrix** (the inequality in Lemma 4.1). For a positive
definite `G` and any vector `s`, `|s_r|² ≤ G_rr · s†G⁻¹s`. It is Cauchy–Schwarz for the inner
product defined by `G⁻¹`, applied to `G e_r` and `s`. -/
theorem normSq_le_mul_re_dotProduct {G : Matrix n n ℂ} (hG : G.PosDef) (s : n → ℂ) (r : n) :
    Complex.normSq (s r) ≤ (G r r).re * (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re := by
  have hGi : G⁻¹.PosDef := hG.inv
  let := G⁻¹.toSeminormedAddCommGroup hGi.posSemidef
  let := G⁻¹.toInnerProductSpace hGi.posSemidef
  have hdet : IsUnit G.det := (Matrix.isUnit_iff_isUnit_det G).1 hG.isUnit
  have hH : Gᴴ = G := hG.isHermitian.eq
  set x : n → ℂ := G *ᵥ Pi.single r 1
  have h1 : (inner ℂ x s : ℂ) = s r := by
    change (G⁻¹ *ᵥ s) ⬝ᵥ star (G *ᵥ Pi.single r 1) = s r
    rw [star_mulVec, hH, dotProduct_comm, ← dotProduct_mulVec, mulVec_mulVec,
      mul_nonsing_inv G hdet, one_mulVec]
    simp
  have h2 : RCLike.re (inner ℂ x x : ℂ) = (G r r).re := by
    change RCLike.re ((G⁻¹ *ᵥ (G *ᵥ Pi.single r 1)) ⬝ᵥ star (G *ᵥ Pi.single r 1)) = (G r r).re
    rw [mulVec_mulVec, nonsing_inv_mul G hdet, one_mulVec]
    simp
  have h3 : RCLike.re (inner ℂ s s : ℂ) = (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re := by
    change RCLike.re ((G⁻¹ *ᵥ s) ⬝ᵥ star s) = _
    rw [dotProduct_comm]
    rfl
  have hcs := inner_mul_inner_self_le (𝕜 := ℂ) x s
  rw [h2, h3, norm_inner_symm s x, h1] at hcs
  rw [Complex.normSq_eq_norm_sq, sq]
  exact hcs

/-- The soft cell `|s_r|² / (G_rr · s†G⁻¹s)` of the site `r`: the paper's `u_r R`. -/
noncomputable def softCell (G : Matrix n n ℂ) (s : n → ℂ) (r : n) : ℝ :=
  Complex.normSq (s r) / ((G r r).re * (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re)

/-- A soft cell is at most `1`. -/
theorem softCell_le_one {G : Matrix n n ℂ} (hG : G.PosDef) (s : n → ℂ) (r : n) :
    softCell G s r ≤ 1 := by
  have hq : 0 ≤ (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re := hG.inv.posSemidef.re_dotProduct_nonneg s
  have hr : 0 ≤ (G r r).re := (Complex.nonneg_iff.1 (hG.diag_pos (i := r)).le).1
  exact div_le_one_of_le₀ (normSq_le_mul_re_dotProduct hG s r) (mul_nonneg hr hq)

end CauchySchwarz

section Sizes

variable {V R : Type*} [Fintype R] [DecidableEq R] [Nonempty R] {c : R → V → ℝ}
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {η : ∀ n, Measure (Ω n)} {y : ∀ n, Ω n → V}
  {t ε : ℕ → ℝ} {E : ∀ n, Set (Ω n)} {G : ℕ → Matrix R R ℂ} {s : ∀ n, Ω n → R → ℂ}
  {θ : ℕ → R → ℝ}

/-- **Lemma 4.1 in any basis.** Let `G n` be positive definite with diagonal
`G_rr = exp(t_n θ_r)`. Suppose that outside `E n` the sections satisfy
`|s_r|² ≤ exp(-t_n (c_r ∘ y - ε_n))` and `|s_r|² ≥ exp(-t_n (c_r ∘ y + ε_n))`, and that each
soft cell has mass `1/N` (the diagonal of the balanced equation). Then the soft cells are
`SoftCells` with error `2ε`. Neither bound is needed on `E n`, where the soft cells are bounded by
`1` instead. -/
theorem softCells_of_sizes (hG : ∀ n, (G n).PosDef)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r)) (hε : Tendsto ε atTop (𝓝 0))
    (hE : ∀ n, MeasurableSet (E n)) (hEη : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0))
    (hup : ∀ n r, ∀ ω ∉ E n,
      Complex.normSq (s n ω r) ≤ Real.exp (-(t n * (c r (y n ω) - ε n))))
    (hlow : ∀ n r, ∀ ω ∉ E n,
      Real.exp (-(t n * (c r (y n ω) + ε n))) ≤ Complex.normSq (s n ω r))
    (hbal : ∀ r n, ∫⁻ ω, ENNReal.ofReal (softCell (G n) (s n ω) r) ∂η n =
      (Fintype.card R : ℝ≥0∞)⁻¹) :
    SoftCells η y t (fun n ↦ 2 * ε n) E c θ
      (fun r n ω ↦ ENNReal.ofReal (softCell (G n) (s n ω) r)) (Fintype.card R : ℝ≥0∞)⁻¹ where
  tendsto_error := by simpa using hε.const_mul 2
  measurableSet := hE
  tendsto_measure := hEη
  le_one r n ω := ENNReal.ofReal_le_one.2 (softCell_le_one (hG n) _ r)
  le_exp r n ω hω := by
    refine ENNReal.ofReal_le_ofReal ?_
    set x := y n ω
    set q := (star (s n ω) ⬝ᵥ ((G n)⁻¹ *ᵥ s n ω)).re
    obtain ⟨γ, hγ⟩ := exists_eq_envelope (c := c) (v := θ n) x
    -- the quadratic form is at least the normalised size of the minimising section
    have hq : Real.exp (-(t n * (envelope c (θ n) x + ε n))) ≤ q := by
      have hcs := normSq_le_mul_re_dotProduct (hG n) (s n ω) γ
      rw [hθ n γ] at hcs
      have hl := (hlow n γ ω hω).trans hcs
      rw [← hγ]
      calc Real.exp (-(t n * (c γ x + θ n γ + ε n)))
          = Real.exp (-(t n * (c γ x + ε n))) * (Real.exp (t n * θ n γ))⁻¹ := by
            rw [← Real.exp_neg, ← Real.exp_add]
            ring_nf
        _ ≤ q := by
            rw [← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _), mul_comm q]
            exact hl
    have hden : 0 < (G n r r).re * q := by
      rw [hθ n r]
      exact mul_pos (Real.exp_pos _) ((Real.exp_pos _).trans_le hq)
    rw [softCell, div_le_iff₀ hden]
    calc Complex.normSq (s n ω r)
        ≤ Real.exp (-(t n * (c r x - ε n))) := hup n r ω hω
      _ = Real.exp (-(t n * (margin c (θ n) r x - 2 * ε n))) *
            (Real.exp (t n * θ n r) * Real.exp (-(t n * (envelope c (θ n) x + ε n)))) := by
          rw [← Real.exp_add, ← Real.exp_add]
          simp only [margin]
          ring_nf
      _ ≤ Real.exp (-(t n * (margin c (θ n) r x - 2 * ε n))) * ((G n r r).re * q) := by
          rw [hθ n r]
          gcongr
  lintegral_eq := hbal

/-- **Limit of the Gram exponents from section sizes**, under these hypotheses: the setting of
Section 4 with a compact connected support `B`; a basis whose Gram matrices `G n` (positive
definite, with the diagonal of the balanced equation) define exponents `θ` with `min θ = 0`;
upper and lower bounds on the section sizes off thin sets; and weights `f` whose closed cells
all have volume `1/N`, with `min f = 0`. Then `θ n → f`. -/
theorem tendsto_of_sizes [PseudoMetricSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
    [∀ n, IsProbabilityMeasure (η n)] {μs : ℕ → ProbabilityMeasure V} {μ : ProbabilityMeasure V}
    {B : Set V} (hS : LimitSetting η y μs μ t) (hc : ∀ r, Continuous (c r))
    (hB : CompactConnectedSupport (μ : Measure V) B) (hG : ∀ n, (G n).PosDef)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (hθ0 : ∀ n, univ.inf' univ_nonempty (θ n) = 0) (hε : Tendsto ε atTop (𝓝 0))
    (hE : ∀ n, MeasurableSet (E n)) (hEη : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0))
    (hup : ∀ n r, ∀ ω ∉ E n,
      Complex.normSq (s n ω r) ≤ Real.exp (-(t n * (c r (y n ω) - ε n))))
    (hlow : ∀ n r, ∀ ω ∉ E n,
      Real.exp (-(t n * (c r (y n ω) + ε n))) ≤ Complex.normSq (s n ω r))
    (hbal : ∀ r n, ∫⁻ ω, ENNReal.ofReal (softCell (G n) (s n ω) r) ∂η n =
      (Fintype.card R : ℝ≥0∞)⁻¹)
    {f : R → ℝ} (hf : ∀ r, (μ : Measure V).real (cell c f r) = (Fintype.card R : ℝ)⁻¹)
    (hf0 : univ.inf' univ_nonempty f = 0) : Tendsto θ atTop (𝓝 f) :=
  tendsto_of_softCells hS hc hB (softCells_of_sizes hG hθ hε hE hEη hup hlow hbal) hθ0 hf hf0

end Sizes

end Posture.Balanced
