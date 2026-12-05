import Posture.Balanced.Domination
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Correlations from the balanced equation

The correlation bound (4.10) of the paper controls a normalised Gram entry by the
overlap of two soft cells. Combined with concentration on disjoint hard cells, it gives the
asymptotic orthogonality in Theorem 4.3.
-/

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- The Gram matrix normalised to have diagonal entries equal to one. -/
noncomputable def correlationMatrix (G : Matrix R R ℂ) : Matrix R R ℂ :=
  fun r r' ↦ G r r' / (Real.sqrt ((G r r).re * (G r' r').re) : ℂ)

/-- The integrand in the full balanced equation for the Gram matrix. -/
noncomputable def gramIntegrand (G : Matrix R R ℂ) (s : R → ℂ) (r r' : R) : ℂ :=
  s r * star (s r') / ((star s ⬝ᵥ (G⁻¹ *ᵥ s)).re : ℂ)

/-- The norm of the normalised Gram integrand is the overlap of its two soft cells. -/
theorem norm_gramIntegrand_div_sqrt {G : Matrix R R ℂ} (hG : G.PosDef) (s : R → ℂ)
    (r r' : R) :
    ‖gramIntegrand G s r r' / (Real.sqrt ((G r r).re * (G r' r').re) : ℂ)‖ =
      Real.sqrt (softCell G s r * softCell G s r') := by
  have hq : 0 ≤ (star s ⬝ᵥ (G⁻¹ *ᵥ s)).re := hG.inv.posSemidef.re_dotProduct_nonneg s
  have hg : ∀ a, 0 ≤ (G a a).re := fun a ↦
    (Complex.pos_iff.1 (hG.diag_pos (i := a))).1.le
  simp only [gramIntegrand, norm_div, norm_mul, norm_star, Complex.norm_real,
    Real.norm_of_nonneg hq, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  rw [softCell, softCell, div_mul_div_comm, mul_mul_mul_comm (G r r).re _ (G r' r').re]
  rw [Real.sqrt_div (mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)),
    Real.sqrt_mul (mul_nonneg (hg r) (hg r')), Real.sqrt_mul_self hq,
    Real.sqrt_mul (Complex.normSq_nonneg _), ← Complex.norm_def, ← Complex.norm_def]
  ring

/-- Exponential bounds for two soft cells give the averaged bound for their overlap. -/
theorem sqrt_mul_softCell_le_exp {G : Matrix R R ℂ} (hG : G.PosDef) (s : R → ℂ)
    (r r' : R) {x x' : ℝ} (hr : softCell G s r ≤ Real.exp x)
    (hr' : softCell G s r' ≤ Real.exp x') :
    Real.sqrt (softCell G s r * softCell G s r') ≤ Real.exp ((x + x') / 2) := by
  rw [Real.sqrt_le_left (Real.exp_pos _).le]
  calc softCell G s r * softCell G s r' ≤ Real.exp x * Real.exp x' :=
        mul_le_mul hr hr' (softCell_nonneg hG s r') (Real.exp_pos _).le
    _ = Real.exp ((x + x') / 2) ^ 2 := by
        simp [pow_two, ← Real.exp_add]

omit [Fintype R] [DecidableEq R] in
/-- Positive definite Gram matrices have correlation diagonal equal to one. -/
@[simp] theorem correlationMatrix_apply_self {G : Matrix R R ℂ} (hG : G.PosDef) (r : R) :
    correlationMatrix G r r = 1 := by
  have hg := Complex.pos_iff.1 (hG.diag_pos (i := r))
  have hr : ((G r r).re : ℂ) = G r r := Complex.ext rfl hg.2
  rw [correlationMatrix, Real.sqrt_mul_self hg.1.le, hr, div_self (hG.diag_pos (i := r)).ne']

/-- The diagonal normalised Gram integrand is the corresponding soft cell. -/
theorem gramIntegrand_self_div_sqrt {G : Matrix R R ℂ} (hG : G.PosDef) (s : R → ℂ)
    (r : R) :
    gramIntegrand G s r r / (Real.sqrt ((G r r).re * (G r r).re) : ℂ) =
      (softCell G s r : ℂ) := by
  simp only [gramIntegrand, Complex.star_def, Complex.mul_conj,
    Real.sqrt_mul_self (Complex.pos_iff.1 (hG.diag_pos (i := r))).1.le, softCell,
    Complex.ofReal_div, Complex.ofReal_mul]
  ring

section Integral

variable {Ω : Type*} [MeasurableSpace Ω] {η : Measure Ω} {G : Matrix R R ℂ}
  {s : Ω → R → ℂ}

/-- The full balanced equation after normalising each Gram entry. -/
theorem correlationMatrix_eq_integral
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (r r' : R) :
    correlationMatrix G r r' = Fintype.card R * ∫ ω,
      gramIntegrand G (s ω) r r' / (Real.sqrt ((G r r).re * (G r' r').re) : ℂ) ∂η := by
  rw [correlationMatrix, integral_div, hbal r r', mul_div_assoc]

/-- The diagonal of the full balanced equation gives each soft cell integral `1/N`. -/
theorem integral_softCell_eq_inv_card (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (r : R) : ∫ ω, softCell G (s ω) r ∂η = (Fintype.card R : ℝ)⁻¹ := by
  have h := correlationMatrix_eq_integral hbal r r
  simp only [correlationMatrix_apply_self hG, gramIntegrand_self_div_sqrt hG,
    integral_complex_ofReal] at h
  have hreal : (1 : ℝ) = Fintype.card R * ∫ ω, softCell G (s ω) r ∂η := by exact_mod_cast h
  exact eq_inv_of_mul_eq_one_right hreal.symm

/-- The diagonal balanced equation gives the extended integrals required by `SoftCells`. -/
theorem lintegral_softCell_eq_inv_card (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (r : R) : ∫⁻ ω, ENNReal.ofReal (softCell G (s ω) r) ∂η =
      (Fintype.card R : ℝ≥0∞)⁻¹ := by
  let : Nonempty R := ⟨r⟩
  have hi := integral_softCell_eq_inv_card hG hbal r
  have hint : Integrable (fun ω ↦ softCell G (s ω) r) η :=
    Integrable.of_integral_ne_zero
      (hi.symm ▸ inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero))
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Eventually.of_forall fun ω ↦ softCell_nonneg hG (s ω) r), hi,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]

/-- **Correlation bound** (equation (4.10)), with a real integral. -/
theorem norm_correlationMatrix_le (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (r r' : R) :
    ‖correlationMatrix G r r'‖ ≤ Fintype.card R *
      ∫ ω, Real.sqrt (softCell G (s ω) r * softCell G (s ω) r') ∂η := by
  rw [correlationMatrix_eq_integral hbal, norm_mul, Complex.norm_natCast]
  gcongr
  simpa only [norm_gramIntegrand_div_sqrt hG] using
    norm_integral_le_integral_norm (μ := η) (fun ω ↦
      gramIntegrand G (s ω) r r' / (Real.sqrt ((G r r).re * (G r' r').re) : ℂ))

/-- **Correlation bound** (equation (4.10)). The full balanced equation bounds a correlation
by the overlap of its two soft cells. No regularity of the sections is needed for this
extended-nonnegative integral bound. -/
theorem enorm_correlationMatrix_le (hG : G.PosDef)
    (hbal : ∀ r r', G r r' = Fintype.card R * ∫ ω, gramIntegrand G (s ω) r r' ∂η)
    (r r' : R) :
    ‖correlationMatrix G r r'‖ₑ ≤ Fintype.card R *
      ∫⁻ ω, ENNReal.ofReal (Real.sqrt (softCell G (s ω) r * softCell G (s ω) r')) ∂η := by
  rw [correlationMatrix_eq_integral hbal, ← ofReal_norm, norm_mul, Complex.norm_natCast,
    ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
  gcongr
  simpa only [← ofReal_norm, norm_gramIntegrand_div_sqrt hG] using
    enorm_integral_le_lintegral_enorm (μ := η) (fun ω ↦
      gramIntegrand G (s ω) r r' / (Real.sqrt ((G r r).re * (G r' r').re) : ℂ))

end Integral

section Limit

variable {V : Type*} [Nonempty R] [PseudoMetricSpace V] [MeasurableSpace V]
  [OpensMeasurableSpace V] {c : R → V → ℝ} {Ω : ℕ → Type*}
  [∀ n, MeasurableSpace (Ω n)] {η : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (η n)] {y : ∀ n, Ω n → V}
  {μs : ℕ → ProbabilityMeasure V} {μ : ProbabilityMeasure V} {t ε : ℕ → ℝ}
  {θ : ℕ → R → ℝ} {f : R → ℝ} {E : ∀ n, Set (Ω n)}
  {G : ℕ → Matrix R R ℂ} {s : ∀ n, Ω n → R → ℂ}

/-- The overlap of soft cells of two distinct sites tends to zero at equal-volume weights. -/
theorem tendsto_lintegral_softCell_overlap (hS : LimitSetting η y μs μ t)
    (hc : ∀ r, Continuous (c r)) (hG : ∀ n, (G n).PosDef)
    (ha : SoftCells η y t ε E c θ
      (fun r n ω ↦ ENNReal.ofReal (softCell (G n) (s n ω) r)) (Fintype.card R : ℝ≥0∞)⁻¹)
    (hθ : Tendsto θ atTop (𝓝 f))
    (hf : ∀ r, (μ : Measure V).real (Laguerre.cell c f r) = (Fintype.card R : ℝ)⁻¹)
    {r r' : R} (hrr' : r ≠ r') :
    Tendsto (fun n ↦ ∫⁻ ω, ENNReal.ofReal (Real.sqrt
      (softCell (G n) (s n ω) r * softCell (G n) (s n ω) r')) ∂η n) atTop (𝓝 0) := by
  apply tendsto_lintegral_pair hS hc hθ ha.tendsto_error ha.measurableSet
    ha.tendsto_measure hf hrr'
  · exact fun n ω ↦ ENNReal.ofReal_le_one.2 (Real.sqrt_le_one.2 (by
      simpa using mul_le_mul (softCell_le_one (hG n) _ r)
        (softCell_le_one (hG n) _ r') (softCell_nonneg (hG n) _ r') zero_le_one))
  · intro n ω hω
    have hr := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 (ha.le_exp r n ω hω)
    have hr' := (ENNReal.ofReal_le_ofReal_iff (Real.exp_pos _).le).1 (ha.le_exp r' n ω hω)
    convert ENNReal.ofReal_le_ofReal
      (sqrt_mul_softCell_le_exp (hG n) (s n ω) r r' hr hr') using 1
    congr 2; ring

/-- **Asymptotic orthogonality** (Theorem 4.3). The full balanced equation and
soft cells whose weights converge to equal-volume weights imply that the correlation
matrices converge to the identity. The costs and the ambient space are arbitrary. -/
theorem tendsto_correlationMatrix_of_softCells (hS : LimitSetting η y μs μ t)
    (hc : ∀ r, Continuous (c r)) (hG : ∀ n, (G n).PosDef)
    (ha : SoftCells η y t ε E c θ
      (fun r n ω ↦ ENNReal.ofReal (softCell (G n) (s n ω) r)) (Fintype.card R : ℝ≥0∞)⁻¹)
    (hbal : ∀ n r r', G n r r' = Fintype.card R *
      ∫ ω, gramIntegrand (G n) (s n ω) r r' ∂η n)
    (hθ : Tendsto θ atTop (𝓝 f))
    (hf : ∀ r, (μ : Measure V).real (Laguerre.cell c f r) = (Fintype.card R : ℝ)⁻¹) :
    Tendsto (fun n ↦ correlationMatrix (G n)) atTop (𝓝 1) := by
  refine tendsto_pi_nhds.2 fun r ↦ tendsto_pi_nhds.2 fun r' ↦ ?_
  by_cases hrr' : r ≠ r'
  · rw [Matrix.one_apply_ne hrr', tendsto_zero_iff_enorm_tendsto_zero]
    have hpair := tendsto_lintegral_softCell_overlap hS hc hG ha hθ hf hrr'
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ?_
      (Eventually.of_forall fun _ ↦ bot_le)
      (Eventually.of_forall fun n ↦ enorm_correlationMatrix_le (hG n) (hbal n) r r')
    simpa using ENNReal.Tendsto.const_mul (a := (Fintype.card R : ℝ≥0∞)) hpair
      (Or.inr (ENNReal.natCast_ne_top _))
  · rcases not_not.mp hrr' with rfl
    simpa only [correlationMatrix_apply_self (hG _), Matrix.one_apply_eq] using
      (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (1 : ℂ)) atTop (𝓝 1))

/-- **Convergence and orthogonality from section sizes.** Under the geometric inputs of
Section 4, the section-size estimates off thin sets and the full balanced equation imply
both convergence of the normalised Gram weights and convergence of the correlations to the
identity. The diagonal soft-cell masses are deduced from the full equation. -/
theorem tendsto_weights_and_correlationMatrix_of_sizes (hS : LimitSetting η y μs μ t)
    (hc : ∀ r, Continuous (c r)) {B : Set V}
    (hB : CompactConnectedSupport (μ : Measure V) B) (hG : ∀ n, (G n).PosDef)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (hθ0 : ∀ n, univ.inf' univ_nonempty (θ n) = 0) (hε : Tendsto ε atTop (𝓝 0))
    (hE : ∀ n, MeasurableSet (E n)) (hEη : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0))
    (hup : ∀ n r, ∀ ω ∉ E n,
      Complex.normSq (s n ω r) ≤ Real.exp (-(t n * (c r (y n ω) - ε n))))
    (hlow : ∀ n r, ∀ ω ∉ E n,
      Real.exp (-(t n * (c r (y n ω) + ε n))) ≤ Complex.normSq (s n ω r))
    (hbal : ∀ n r r', G n r r' = Fintype.card R *
      ∫ ω, gramIntegrand (G n) (s n ω) r r' ∂η n)
    (hf : ∀ r, (μ : Measure V).real (Laguerre.cell c f r) = (Fintype.card R : ℝ)⁻¹)
    (hf0 : univ.inf' univ_nonempty f = 0) :
    Tendsto θ atTop (𝓝 f) ∧ Tendsto (fun n ↦ correlationMatrix (G n)) atTop (𝓝 1) := by
  have ha := softCells_of_sizes hG hθ hε hE hEη hup hlow
    (fun r n ↦ lintegral_softCell_eq_inv_card (hG n) (hbal n) r)
  have hlim := tendsto_of_softCells hS hc hB ha hθ0 hf hf0
  exact ⟨hlim, tendsto_correlationMatrix_of_softCells hS hc hG ha hbal hlim hf⟩

end Limit

end Posture.Balanced
