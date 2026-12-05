import Posture.Balanced.Correlations
import Posture.Laguerre.CostTransform
import Mathlib.Analysis.Normed.Operator.Bilinear

/-!
# Balanced limits on paired site and position spaces

Sites lie in a vector space `M`; logarithmic positions and the source measure lie in a
separate space `N`. A continuous bilinear pairing gives the costs
`b(y) - scale * ⟨site r, y⟩`. For polar polytopes, one samples the boundary `A ⊆ M` and takes
the limiting support on the boundary `B ⊆ N`. No identification of `A` with `B`, no symmetry
of either polytope, and no uniformity of the source measure are assumed.

The limit argument needs only these costs and the stated geometric inputs. Polarity itself
is not an additional hypothesis of that argument. The common term `b` allows changes of
reference metric, and the positive scale records the paper's factor `2/n` in (5.11).
-/

open Matrix MeasureTheory Filter Topology Finset
open scoped ComplexOrder ENNReal

namespace Posture.Balanced

variable {M N R : Type*} [NormedAddCommGroup M] [NormedSpace ℝ M]
  [NormedAddCommGroup N] [NormedSpace ℝ N]

/-- Costs from the pairing of two separate spaces, with a common source term. -/
noncomputable def pairingCost (pairing : M →L[ℝ] N →L[ℝ] ℝ) (sites : R → M)
    (scale : ℝ) (b : N → ℝ) (r : R) (y : N) : ℝ :=
  scale * -(pairing (sites r) y) + b y

/-- Every site has a continuous cost when the common source term is continuous. -/
theorem continuous_pairingCost (pairing : M →L[ℝ] N →L[ℝ] ℝ) (sites : R → M)
    (scale : ℝ) {b : N → ℝ} (hb : Continuous b) (r : R) :
    Continuous (pairingCost pairing sites scale b r) :=
  (((pairing (sites r)).continuous.neg).const_mul scale).add hb

/-- The polar cost convention changes weights by the positive scale and preserves cells. -/
theorem cell_pairingCost (pairing : M →L[ℝ] N →L[ℝ] ℝ) (sites : R → M)
    {scale : ℝ} (hscale : 0 < scale) (b : N → ℝ) (f : R → ℝ) (r : R) :
    Laguerre.cell (pairingCost pairing sites scale b) (fun r ↦ scale * f r) r =
      Laguerre.cell (fun r y ↦ -(pairing (sites r) y)) f r :=
  Laguerre.cell_mul_add_common hscale b r

section Limit

variable [Fintype R] [DecidableEq R] [Nonempty R] [MeasurableSpace N]
  [OpensMeasurableSpace N] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
  {η : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (η n)] {y : ∀ n, Ω n → N}
  {μs : ℕ → ProbabilityMeasure N} {ν : ProbabilityMeasure N} {t ε : ℕ → ℝ}
  {θ : ℕ → R → ℝ} {f : R → ℝ} {E : ∀ n, Set (Ω n)}
  {G : ℕ → Matrix R R ℂ} {s : ∀ n, Ω n → R → ℂ}

/-- **Fixed-level limits on paired spaces.** With the geometric inputs of Section 4 and
section costs `b(y) - scale * ⟨site r, y⟩`, the Gram weights converge to `scale * f`, where
`f` solves the equal-volume problem for the cost `-⟨site r, y⟩`. Correlations tend to the
identity. In the paper's polar dictionary, `scale = 2/n` and `b = 2/n`, with the sequence
parameter `t` equal to `k * (-log|τ|)`. If `t = -log|τ|`, use `scale = b = 2k/n` instead. -/
theorem tendsto_weights_and_correlationMatrix_of_pairing_sizes
    (pairing : M →L[ℝ] N →L[ℝ] ℝ) (sites : R → M) {scale : ℝ} (hscale : 0 < scale)
    {b : N → ℝ} (hb : Continuous b) (hS : LimitSetting η y μs ν t) {B : Set N}
    (hB : CompactConnectedSupport (ν : Measure N) B) (hG : ∀ n, (G n).PosDef)
    (hθ : ∀ n r, (G n r r).re = Real.exp (t n * θ n r))
    (hθ0 : ∀ n, univ.inf' univ_nonempty (θ n) = 0) (hε : Tendsto ε atTop (𝓝 0))
    (hE : ∀ n, MeasurableSet (E n)) (hEη : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0))
    (hup : ∀ n r, ∀ ω ∉ E n, Complex.normSq (s n ω r) ≤
      Real.exp (-(t n * (pairingCost pairing sites scale b r (y n ω) - ε n))))
    (hlow : ∀ n r, ∀ ω ∉ E n,
      Real.exp (-(t n * (pairingCost pairing sites scale b r (y n ω) + ε n))) ≤
        Complex.normSq (s n ω r))
    (hbal : ∀ n r r', G n r r' = Fintype.card R *
      ∫ ω, gramIntegrand (G n) (s n ω) r r' ∂η n)
    (hf : ∀ r, (ν : Measure N).real
      (Laguerre.cell (fun r y ↦ -(pairing (sites r) y)) f r) = (Fintype.card R : ℝ)⁻¹)
    (hf0 : univ.inf' univ_nonempty f = 0) :
    Tendsto θ atTop (𝓝 (fun r ↦ scale * f r)) ∧
      Tendsto (fun n ↦ correlationMatrix (G n)) atTop (𝓝 1) := by
  have hfscale0 : univ.inf' univ_nonempty (fun r ↦ scale * f r) = 0 := by
    simpa [hf0] using
      (map_finset_inf' (OrderIso.mulLeft₀ scale hscale) univ_nonempty f).symm
  have hfscale : ∀ r, (ν : Measure N).real
      (Laguerre.cell (pairingCost pairing sites scale b) (fun r ↦ scale * f r) r) =
        (Fintype.card R : ℝ)⁻¹ := by
    simpa only [cell_pairingCost pairing sites hscale b f] using hf
  exact tendsto_weights_and_correlationMatrix_of_sizes hS
    (continuous_pairingCost pairing sites scale hb) hB hG hθ hθ0 hε hE hEη hup hlow
    hbal hfscale hfscale0

end Limit

end Posture.Balanced
