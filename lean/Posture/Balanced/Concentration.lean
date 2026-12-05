import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.Order.Filter.ENNReal
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The concentration lemma

The single estimate behind all limiting statements of Section 4 of the paper (Lemma
3.3): a quantity suppressed like `exp(-t q)` survives in the limit only where `q`
vanishes, and weak convergence of the measures is enough to see this.

The setting is that of the paper. Probability spaces `(Ω n, η n)` stand for the fibres `X_τ`
with their balancing measures, and measurable maps `y n : Ω n → V` for the logarithmic map. The
images `μs n = (y n)_* η n` (the paper's `λ_τ`) converge weakly to `μ` (the paper's `ν`). The
functions `a n` on `Ω n` are bounded by `1`, and by `exp(-t_n q_n(y n ω))` outside exceptional
sets `E n` whose mass tends to zero, with `t_n → ∞` and `q_n → q` uniformly on `V`.

The paper's lemma is the case `E n = ∅`. The exceptional sets allow bases whose
sections vanish on thin sets. Nothing about sections, bases or monomials enters.

## Main definitions

* `Posture.Balanced.LimitSetting`: the probability spaces, the maps to `V`, the weak
  convergence of the image measures, and `t n → ∞`.

## Main statements

* `Posture.Balanced.limsup_lintegral_le_of_le_setOf_le`: the bound by `μ {q ≤ δ}` for one
  `δ > 0`.
* `Posture.Balanced.limsup_lintegral_le_measure_zeroSet`: the concentration lemma,
  `limsup ∫⁻ a n dη n ≤ μ {q = 0}`.

## References

* P. Berglund, T. Hübsch, V. Jejjala, V. Mirjanić, C. Mishra, *Balanced metric potentials at
  the large complex structure limit*, Lemma 3.3.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace Posture.Balanced

variable {V : Type*} [PseudoMetricSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {η : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (η n)] {y : ∀ n, Ω n → V} {μs : ℕ → ProbabilityMeasure V}
  {μ : ProbabilityMeasure V} {t : ℕ → ℝ} {q : V → ℝ} {qs : ℕ → V → ℝ} {a : ∀ n, Ω n → ℝ≥0∞}
  {E : ∀ n, Set (Ω n)}

omit [∀ n, IsProbabilityMeasure (η n)] in
/-- **The setting of Section 4.** Probability spaces `(Ω n, η n)` with measurable maps
`y n : Ω n → V`, whose image measures `μs n` converge weakly to `μ`, along parameters `t n → ∞`.
In the paper these are `X_τ`, the balancing measure, the logarithmic map, `λ_τ → ν` and
`t = -log|τ|`. -/
structure LimitSetting (η : ∀ n, Measure (Ω n)) (y : ∀ n, Ω n → V)
    (μs : ℕ → ProbabilityMeasure V) (μ : ProbabilityMeasure V) (t : ℕ → ℝ) : Prop where
  measurable : ∀ n, Measurable (y n)
  map_eq : ∀ n, (μs n : Measure V) = (η n).map (y n)
  tendsto : Tendsto μs atTop (𝓝 μ)
  tendsto_atTop : Tendsto t atTop atTop

omit [∀ n, IsProbabilityMeasure (η n)] in
/-- The setting survives passing to a subsequence. -/
theorem LimitSetting.comp (hS : LimitSetting η y μs μ t) {g : ℕ → ℕ}
    (hg : Tendsto g atTop atTop) :
    LimitSetting (fun n ↦ η (g n)) (fun n ↦ y (g n)) (μs ∘ g) μ (t ∘ g) :=
  ⟨fun _ ↦ hS.measurable _, fun _ ↦ hS.map_eq _, hS.tendsto.comp hg, hS.tendsto_atTop.comp hg⟩

omit [PseudoMetricSpace V] [MeasurableSpace V] [OpensMeasurableSpace V] in
/-- Pointwise splitting: if `q_n(x)` is within `δ/2` of `q(x)` and `t_n ≥ 0`, a value bounded by
`min(1, exp(-t_n q_n(x)))` is at most `1` if `q(x) ≤ δ` and at most `exp(-t_n δ/2)` otherwise. -/
theorem le_indicator_add_exp {δ tn : ℝ} {qn : V → ℝ} {b : ℝ≥0∞} {x : V} (htn : 0 ≤ tn)
    (hclose : dist (q x) (qn x) < δ / 2) (hb1 : b ≤ 1)
    (hbe : b ≤ ENNReal.ofReal (Real.exp (-(tn * qn x)))) :
    b ≤ {x | q x ≤ δ}.indicator 1 x + ENNReal.ofReal (Real.exp (-(tn * (δ / 2)))) := by
  by_cases hx : q x ≤ δ
  · rw [indicator_of_mem (by exact hx)]
    exact hb1.trans le_self_add
  · rw [indicator_of_notMem (by exact hx), zero_add]
    refine hbe.trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    rw [Real.dist_eq, abs_lt] at hclose
    nlinarith

omit [∀ n, IsProbabilityMeasure (η n)] in
/-- The integral of `1_F ∘ y n` against `η n` is the mass of `F` for the image measure. -/
theorem LimitSetting.lintegral_indicator_comp (hS : LimitSetting η y μs μ t) {F : Set V}
    (hF : MeasurableSet F) (n : ℕ) :
    ∫⁻ ω, F.indicator 1 (y n ω) ∂η n = (μs n : Measure V) F := by
  rw [hS.map_eq n, ← lintegral_indicator_one (μ := (η n).map (y n)) hF,
    lintegral_map (measurable_one.indicator hF) (hS.measurable n)]

/-- **One level.** For every `δ > 0`, `limsup ∫⁻ a n dη n ≤ μ {q ≤ δ}`. -/
theorem limsup_lintegral_le_of_le_setOf_le (hS : LimitSetting η y μs μ t) (hq : Continuous q)
    (hqs : TendstoUniformly qs q atTop)
    (hE : ∀ n, MeasurableSet (E n)) (hEη : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0))
    (ha1 : ∀ n ω, a n ω ≤ 1)
    (hae : ∀ n, ∀ ω ∉ E n, a n ω ≤ ENNReal.ofReal (Real.exp (-(t n * qs n (y n ω)))))
    {δ : ℝ} (hδ : 0 < δ) :
    limsup (fun n ↦ ∫⁻ ω, a n ω ∂η n) atTop ≤ (μ : Measure V) {x | q x ≤ δ} := by
  set F : Set V := {x | q x ≤ δ}
  have hF : IsClosed F := isClosed_le hq continuous_const
  set e : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(t n * (δ / 2))))
  have he : Tendsto e atTop (𝓝 0) := by
    rw [← ENNReal.ofReal_zero]
    refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
    exact tendsto_neg_atTop_atBot.comp (hS.tendsto_atTop.atTop_mul_const (by linarith))
  set c : ℕ → ℝ≥0∞ := fun n ↦ e n + η n (E n)
  have hc : Tendsto c atTop (𝓝 0) := by simpa using he.add hEη
  have hbound : ∀ᶠ n in atTop, ∫⁻ ω, a n ω ∂η n ≤ (μs n : Measure V) F + c n := by
    filter_upwards [Metric.tendstoUniformly_iff.1 hqs (δ / 2) (by linarith),
      hS.tendsto_atTop.eventually_ge_atTop 0] with n hn htn
    calc ∫⁻ ω, a n ω ∂η n
        ≤ ∫⁻ ω, (F.indicator 1 (y n ω) + e n + (E n).indicator 1 ω) ∂η n := by
          refine lintegral_mono fun ω ↦ ?_
          by_cases hω : ω ∈ E n
          · rw [indicator_of_mem hω, Pi.one_apply]
            exact (ha1 n ω).trans le_add_self
          · rw [indicator_of_notMem hω, add_zero]
            exact le_indicator_add_exp htn (hn _) (ha1 n ω) (hae n ω hω)
      _ = (μs n : Measure V) F + c n := by
          rw [lintegral_add_right _ (measurable_one.indicator (hE n)),
            lintegral_add_right _ measurable_const,
            hS.lintegral_indicator_comp hF.measurableSet, lintegral_const, measure_univ,
            mul_one, lintegral_indicator_one (hE n), add_assoc]
  refine ENNReal.le_of_forall_pos_le_add fun ε hε _ ↦ ?_
  have hev : ∀ᶠ n in atTop, ∫⁻ ω, a n ω ∂η n ≤ (μs n : Measure V) F + ε := by
    filter_upwards [hbound, hc.eventually (gt_mem_nhds (ENNReal.coe_pos.2 hε))] with n h1 h2
    exact h1.trans (add_le_add le_rfl h2.le)
  calc limsup (fun n ↦ ∫⁻ ω, a n ω ∂η n) atTop
      ≤ limsup (fun n ↦ (μs n : Measure V) F + ε) atTop := limsup_le_limsup hev
    _ = limsup (fun n ↦ (μs n : Measure V) F) atTop + ε :=
        limsup_add_const _ _ _ (by isBoundedDefault) (by isBoundedDefault)
    _ ≤ (μ : Measure V) F + ε :=
        add_le_add (ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hS.tendsto hF) le_rfl

/-- **Concentration lemma** (Lemma 3.3 of the paper, which is the case
`E n = ∅`). Let `(y n)_* η n → μ` weakly, `t n → ∞`, and `q_n → q` uniformly with `q ≥ 0`
continuous. Let `a n ≤ 1`, and `a n ≤ exp(-t_n q_n ∘ y n)` outside measurable sets `E n` with
`η n (E n) → 0`. Then `limsup ∫⁻ a n dη n ≤ μ {q = 0}`. -/
theorem limsup_lintegral_le_measure_zeroSet (hS : LimitSetting η y μs μ t) (hq : Continuous q)
    (hq0 : ∀ x, 0 ≤ q x)
    (hqs : TendstoUniformly qs q atTop) (hE : ∀ n, MeasurableSet (E n))
    (hEη : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0)) (ha1 : ∀ n ω, a n ω ≤ 1)
    (hae : ∀ n, ∀ ω ∉ E n, a n ω ≤ ENNReal.ofReal (Real.exp (-(t n * qs n (y n ω))))) :
    limsup (fun n ↦ ∫⁻ ω, a n ω ∂η n) atTop ≤ (μ : Measure V) {x | q x = 0} := by
  set s : ℕ → Set V := fun m ↦ {x | q x ≤ 1 / ((m : ℝ) + 1)}
  have hanti : Antitone s := fun m m' hmm' x (hx : q x ≤ _) ↦ by
    refine hx.trans (one_div_le_one_div_of_le (by positivity) ?_)
    exact_mod_cast Nat.add_le_add_right hmm' 1
  have hinter : (⋂ m, s m) = {x | q x = 0} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq, s]
    refine ⟨fun h ↦ le_antisymm (le_of_forall_pos_le_add fun ε hε ↦ ?_) (hq0 x), fun h m ↦ ?_⟩
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
      linarith [h m]
    · rw [h]
      positivity
  have hlim := tendsto_measure_iInter_atTop (μ := (μ : Measure V))
    (fun m ↦ (isClosed_le hq continuous_const).measurableSet.nullMeasurableSet) hanti
    ⟨0, measure_ne_top _ _⟩
  rw [hinter] at hlim
  exact ge_of_tendsto hlim (Eventually.of_forall fun m ↦
    limsup_lintegral_le_of_le_setOf_le hS hq hqs hE hEη ha1 hae (by positivity))

end Posture.Balanced
