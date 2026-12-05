import Posture.Balanced.Concentration
import Posture.Laguerre.Comparison
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Rigidity: the abstract core of Section 4

Section 4 of the paper deduces Theorem A from four inputs:

1. *soft cells*: for each site `r`, a function `a_r ≤ min(1, exp(-t h^θ_r))` of mass `1/N`, where
   `h^θ_r` is the margin of the Gram exponents `θ` (Lemma 4.1);
2. weak convergence of the logarithmic images of the balancing measures to `ν`, which has compact
   connected support `B` (Proposition 3.2);
3. bounded spread of the Gram exponents (Lemma 4.2), itself a consequence of 1 and 2;
4. equal-volume weights `f`, whose closed cells all have volume exactly `1/N`
   (Theorem 2.4).

None of these mentions monomials. This file proves the deduction for an abstract finite set of
sites `R` with continuous costs `c r` on a pseudo-metric space `V`. So any basis whose
sections give soft cells, with costs that admit equal-volume weights, gets the conclusions
of Theorem A.

The soft-cell bound may hold only up to an error `ε n → 0` in the exponent, so a factor
`e^{o(t)}` costs nothing, and only outside exceptional sets `E n` of vanishing mass, so the
sections may vanish on thin sets. The comparison principle runs on the support `B` of the limit
measure, while the measures themselves live on the ambient space `V`.

## Main definitions

* `Posture.Balanced.SoftCells`: soft cells of a given mass for weights `θ n`.
* `Posture.Balanced.CompactConnectedSupport`: `B` is compact, connected and carries `μ`
  with full support.

## Main statements

* `Posture.Balanced.abs_margin_sub_margin_le`: margins are `2`-Lipschitz in the weights.
* `Posture.Balanced.le_measure_cell`: the cell mass bound in the proof of Theorem 4.3.
* `Posture.Balanced.exists_eventually_le`: bounded spread, Lemma 4.2.
* `Posture.Balanced.eq_of_tendsto`: subsequential rigidity, Theorem 4.3.
* `Posture.Balanced.tendsto_of_softCells`: the weights converge to `f`, Theorem
  4.5 for the Gram exponents.
* `Posture.Balanced.tendsto_lintegral_pair`: quantities suppressed by the gap of two
  distinct sites vanish in the limit, the step to `𝒞 → I`.

## References

* P. Berglund, T. Hübsch, V. Jejjala, V. Mirjanić, C. Mishra, *Balanced metric potentials at
  the large complex structure limit*, Section 4.
-/

open MeasureTheory Filter Topology Set Finset
open scoped ENNReal

namespace Posture.Balanced

open Laguerre

variable {V R : Type*} [Nonempty R] {c : R → V → ℝ}

section Margins

/-- The margin `h^v_r = c_r + v_r - L^v` is `2`-Lipschitz in the weights, for the sup norm. -/
theorem abs_margin_sub_margin_le [Fintype R] (θ v : R → ℝ) (r : R) (x : V) :
    |margin c θ r x - margin c v r x| ≤ 2 * ‖θ - v‖ := by
  have h1 : |θ r - v r| ≤ ‖θ - v‖ := by
    simpa only [Pi.sub_apply, Real.norm_eq_abs] using norm_le_pi_norm (θ - v) r
  obtain ⟨h1l, h1u⟩ := abs_le.1 h1
  obtain ⟨h2l, h2u⟩ := abs_le.1 (abs_envelope_sub_envelope_le (c := c) (v := θ) (w := v) x)
  rw [abs_le]
  simp only [margin]
  constructor <;> linarith

/-- A bound `|F n x - g x| ≤ δ n` with `δ n → 0` gives uniform convergence. -/
theorem tendstoUniformly_of_abs_sub_le {F : ℕ → V → ℝ} {g : V → ℝ} {δ : ℕ → ℝ}
    (hδ : Tendsto δ atTop (𝓝 0)) (h : ∀ n x, |F n x - g x| ≤ δ n) :
    TendstoUniformly F g atTop := by
  rw [Metric.tendstoUniformly_iff]
  intro e he
  filter_upwards [hδ.eventually (gt_mem_nhds he)] with n hn x
  rw [dist_comm, Real.dist_eq]
  exact (h n x).trans_lt hn

variable {θ : ℕ → R → ℝ} {v : R → ℝ} {ε : ℕ → ℝ}

omit [Nonempty R] in
/-- The error bound for the margins, `2 ‖θ n - v‖ + |ε n|`, tends to zero. -/
theorem tendsto_two_mul_norm_add_abs [Fintype R] (hθ : Tendsto θ atTop (𝓝 v))
    (hε : Tendsto ε atTop (𝓝 0)) :
    Tendsto (fun n ↦ 2 * ‖θ n - v‖ + |ε n|) atTop (𝓝 0) := by
  simpa using ((tendsto_iff_norm_sub_tendsto_zero.1 hθ).const_mul 2).add hε.abs

/-- If the weights converge, so do their margins, uniformly, also after subtracting errors
`ε n → 0`. -/
theorem tendstoUniformly_margin_sub [Finite R] (hθ : Tendsto θ atTop (𝓝 v))
    (hε : Tendsto ε atTop (𝓝 0)) (r : R) :
    TendstoUniformly (fun n x ↦ margin c (θ n) r x - ε n) (margin c v r) atTop := by
  have := Fintype.ofFinite R
  refine tendstoUniformly_of_abs_sub_le (tendsto_two_mul_norm_add_abs hθ hε) fun n x ↦ ?_
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_margin_sub_margin_le (c := c) (θ n) v r x)
  have := neg_abs_le (ε n)
  have := le_abs_self (ε n)
  rw [abs_le]
  constructor <;> linarith

/-- The same for the gap `(h_r + h_r')/2` of two sites. -/
theorem tendstoUniformly_gap_sub [Finite R] (hθ : Tendsto θ atTop (𝓝 v))
    (hε : Tendsto ε atTop (𝓝 0)) (r r' : R) :
    TendstoUniformly (fun n x ↦ (margin c (θ n) r x + margin c (θ n) r' x) / 2 - ε n)
      (fun x ↦ (margin c v r x + margin c v r' x) / 2) atTop := by
  have := Fintype.ofFinite R
  refine tendstoUniformly_of_abs_sub_le (tendsto_two_mul_norm_add_abs hθ hε) fun n x ↦ ?_
  obtain ⟨h1, h2⟩ := abs_le.1 (abs_margin_sub_margin_le (c := c) (θ n) v r x)
  obtain ⟨h3, h4⟩ := abs_le.1 (abs_margin_sub_margin_le (c := c) (θ n) v r' x)
  have := neg_abs_le (ε n)
  have := le_abs_self (ε n)
  rw [abs_le]
  constructor <;> linarith

/-- The gap of two sites vanishes exactly on the intersection of their cells. -/
theorem gap_eq_zero_iff [Finite R] {r r' : R} {x : V} :
    (margin c v r x + margin c v r' x) / 2 = 0 ↔ x ∈ cell c v r ∩ cell c v r' := by
  rw [mem_inter_iff, mem_cell_iff_margin_eq_zero, mem_cell_iff_margin_eq_zero]
  have := margin_nonneg (c := c) (v := v) r x
  have := margin_nonneg (c := c) (v := v) r' x
  constructor
  · intro h
    constructor <;> linarith
  · rintro ⟨h1, h2⟩
    rw [h1, h2]
    norm_num

/-- Adding a constant to all weights adds it to their minimum. -/
theorem inf'_add_const [Fintype R] (w : R → ℝ) (s : ℝ) :
    univ.inf' univ_nonempty (fun r ↦ w r + s) = univ.inf' univ_nonempty w + s := by
  obtain ⟨r, -, hr⟩ := univ.exists_mem_eq_inf' univ_nonempty w
  refine le_antisymm ((univ.inf'_le (fun r ↦ w r + s) (mem_univ r)).trans_eq (by rw [hr])) ?_
  exact le_inf' _ _ fun r' _ ↦ by linarith [univ.inf'_le w (mem_univ r')]

end Margins

section Structures

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

omit [Nonempty R] in
/-- **Soft cells** of mass `m` for the weights `θ n` and the costs `c`. These are functions
`a r n ≤ 1` on `Ω n`, one for each site `r`, with `∫⁻ a r n dη n = m`, and
`a r n ≤ exp(-t_n (h^{θ n}_r ∘ y n - ε n))` outside measurable sets `E n`. The errors `ε n` and
the masses `η n (E n)` tend to zero.

Lemma 4.1 of the paper provides them for the Gram exponents, with `m = 1/N`, `ε = 0`
and `E = ∅`: there `a r = u_r R`. -/
structure SoftCells (η : ∀ n, Measure (Ω n)) (y : ∀ n, Ω n → V) (t ε : ℕ → ℝ)
    (E : ∀ n, Set (Ω n)) (c : R → V → ℝ) (θ : ℕ → R → ℝ) (a : R → ∀ n, Ω n → ℝ≥0∞)
    (m : ℝ≥0∞) : Prop where
  tendsto_error : Tendsto ε atTop (𝓝 0)
  measurableSet : ∀ n, MeasurableSet (E n)
  tendsto_measure : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0)
  le_one : ∀ r n ω, a r n ω ≤ 1
  le_exp : ∀ r n, ∀ ω ∉ E n,
    a r n ω ≤ ENNReal.ofReal (Real.exp (-(t n * (margin c (θ n) r (y n ω) - ε n))))
  lintegral_eq : ∀ r n, ∫⁻ ω, a r n ω ∂η n = m

omit [Nonempty R] in
/-- Soft cells survive passing to a subsequence. -/
theorem SoftCells.comp {η : ∀ n, Measure (Ω n)} {y : ∀ n, Ω n → V} {t ε : ℕ → ℝ}
    {E : ∀ n, Set (Ω n)} {θ : ℕ → R → ℝ} {a : R → ∀ n, Ω n → ℝ≥0∞} {m : ℝ≥0∞}
    (ha : SoftCells η y t ε E c θ a m) {g : ℕ → ℕ} (hg : Tendsto g atTop atTop) :
    SoftCells (fun n ↦ η (g n)) (fun n ↦ y (g n)) (t ∘ g) (ε ∘ g) (fun n ↦ E (g n)) c (θ ∘ g)
      (fun r n ↦ a r (g n)) m :=
  ⟨ha.tendsto_error.comp hg, fun _ ↦ ha.measurableSet _, ha.tendsto_measure.comp hg,
    fun r _ ↦ ha.le_one r _, fun r _ ↦ ha.le_exp r _, fun r _ ↦ ha.lintegral_eq r _⟩

/-- `B` is a compact connected support of `ν`: a compact, measurable, preconnected set that
carries all the mass of `ν`, on which `ν` has full support. -/
structure CompactConnectedSupport [TopologicalSpace V] [MeasurableSpace V] (ν : Measure V)
    (B : Set V) : Prop where
  isCompact : IsCompact B
  measurableSet : MeasurableSet B
  isPreconnected : IsPreconnected B
  measure_compl : ν Bᶜ = 0
  measure_ne_zero : ∀ U, IsOpen U → (U ∩ B).Nonempty → ν U ≠ 0

end Structures

section Concentration

variable [PseudoMetricSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {η : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (η n)] {y : ∀ n, Ω n → V} {μs : ℕ → ProbabilityMeasure V}
  {μ : ProbabilityMeasure V} {t ε : ℕ → ℝ} {θ : ℕ → R → ℝ} {v : R → ℝ} {E : ∀ n, Set (Ω n)}

/-- **Cell mass** (proof of Theorem 4.3 of the paper). Soft cells of mass `m` around weights
`θ n → v` leave mass at least `m` on each closed cell of `v`. -/
theorem le_measure_cell [Finite R] (hS : LimitSetting η y μs μ t) (hc : ∀ r, Continuous (c r))
    {a : R → ∀ n, Ω n → ℝ≥0∞} {m : ℝ≥0∞} (ha : SoftCells η y t ε E c θ a m)
    (hθ : Tendsto θ atTop (𝓝 v)) (r : R) : m ≤ (μ : Measure V) (cell c v r) := by
  have h := limsup_lintegral_le_measure_zeroSet hS (continuous_margin hc r) (margin_nonneg r)
    (tendstoUniformly_margin_sub hθ ha.tendsto_error r) ha.measurableSet ha.tendsto_measure
    (ha.le_one r) (ha.le_exp r)
  simp only [ha.lintegral_eq r, limsup_const] at h
  refine h.trans_eq (congrArg _ ?_)
  ext x
  exact mem_cell_iff_margin_eq_zero.symm

/-- **Ties vanish.** If the closed cells of `r` and `r'` for `v` meet in a `μ`-null set, then a
quantity suppressed by the gap `(h_r + h_r')/2` of weights `θ n → v` tends to zero. -/
theorem tendsto_lintegral_zero_of_measure_inter [Finite R] (hS : LimitSetting η y μs μ t)
    (hc : ∀ r, Continuous (c r)) (hθ : Tendsto θ atTop (𝓝 v)) (hε : Tendsto ε atTop (𝓝 0))
    (hE : ∀ n, MeasurableSet (E n)) (hEη : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0)) {r r' : R}
    {b : ∀ n, Ω n → ℝ≥0∞} (hb1 : ∀ n ω, b n ω ≤ 1)
    (hbe : ∀ n, ∀ ω ∉ E n, b n ω ≤ ENNReal.ofReal (Real.exp
      (-(t n * ((margin c (θ n) r (y n ω) + margin c (θ n) r' (y n ω)) / 2 - ε n)))))
    (hnull : (μ : Measure V) (cell c v r ∩ cell c v r') = 0) :
    Tendsto (fun n ↦ ∫⁻ ω, b n ω ∂η n) atTop (𝓝 0) := by
  have h := limsup_lintegral_le_measure_zeroSet hS
    (q := fun x ↦ (margin c v r x + margin c v r' x) / 2)
    (((continuous_margin hc r).add (continuous_margin hc r')).div_const 2)
    (fun x ↦ div_nonneg (add_nonneg (margin_nonneg r x) (margin_nonneg r' x)) zero_le_two)
    (tendstoUniformly_gap_sub hθ hε r r') hE hEη hb1 hbe
  have hzero : {x | (margin c v r x + margin c v r' x) / 2 = 0} = cell c v r ∩ cell c v r' := by
    ext x
    exact gap_eq_zero_iff
  rw [hzero, hnull] at h
  exact ENNReal.tendsto_nhds_zero.2 fun e he ↦
    (eventually_lt_of_limsup_lt (h.trans_lt he)).mono fun n hn ↦ hn.le

end Concentration

section Support

variable [TopologicalSpace V] [MeasurableSpace V] {B : Set V} {ν : Measure V}

omit [Nonempty R] [TopologicalSpace V] in
/-- On a measurable set `B` carrying all the mass of `ν`, the closed cells of the restricted
costs have the same volumes as the cells on the whole space. -/
theorem cellVolumes_comap_subtype (hB : MeasurableSet B) (hνB : ν Bᶜ = 0) (w : R → ℝ) (r : R) :
    cellVolumes (ν.comap ((↑) : B → V)) (fun r (x : B) ↦ c r x) w r = ν.real (cell c w r) := by
  simp only [cellVolumes, Measure.real]
  rw [comap_subtype_coe_apply hB,
    show cell (fun r (x : B) ↦ c r x) w r = ((↑) : B → V) ⁻¹' cell c w r from rfl,
    Subtype.image_preimage_coe, inter_comm, measure_inter_conull hνB]

/-- If every open set meeting `B` has positive mass, the measure induced on `B` is positive on
nonempty open sets. -/
theorem isOpenPosMeasure_comap_subtype (hB : MeasurableSet B) (hνB : ν Bᶜ = 0)
    (hsupp : ∀ U, IsOpen U → (U ∩ B).Nonempty → ν U ≠ 0) :
    (ν.comap ((↑) : B → V)).IsOpenPosMeasure := by
  refine ⟨fun U hU hne ↦ ?_⟩
  obtain ⟨U', hU', rfl⟩ := isOpen_induced_iff.1 hU
  rw [comap_subtype_coe_apply hB, Subtype.image_preimage_coe, inter_comm,
    measure_inter_conull hνB]
  obtain ⟨⟨x, hxB⟩, hx⟩ := hne
  exact hsupp U' hU' ⟨x, hx, hxB⟩

end Support

section Rigidity

variable [Fintype R] [PseudoMetricSpace V] [MeasurableSpace V] [OpensMeasurableSpace V]
  {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {η : ∀ n, Measure (Ω n)}
  [∀ n, IsProbabilityMeasure (η n)] {y : ∀ n, Ω n → V} {μs : ℕ → ProbabilityMeasure V}
  {μ : ProbabilityMeasure V} {t ε : ℕ → ℝ} {θ : ℕ → R → ℝ} {v f : R → ℝ} {B : Set V}
  {E : ∀ n, Set (Ω n)} {a : R → ∀ n, Ω n → ℝ≥0∞}

/-- **Subsequential rigidity** (Theorem 4.3 of the paper, identification of the limit).

Suppose that the weights `θ n → v` carry soft cells of mass `1/N`, `N = card R`, and that the
closed cells of the weights `f` all have volume exactly `1/N`. If `min v = min f = 0`, then
`v = f`. -/
theorem eq_of_tendsto (hS : LimitSetting η y μs μ t) (hc : ∀ r, Continuous (c r))
    (hB : CompactConnectedSupport (μ : Measure V) B)
    (ha : SoftCells η y t ε E c θ a (Fintype.card R : ℝ≥0∞)⁻¹) (hθ : Tendsto θ atTop (𝓝 v))
    (hf : ∀ r, (μ : Measure V).real (cell c f r) = (Fintype.card R : ℝ)⁻¹)
    (hv0 : univ.inf' univ_nonempty v = 0) (hf0 : univ.inf' univ_nonempty f = 0) : v = f := by
  have : PreconnectedSpace B := isPreconnected_iff_preconnectedSpace.1 hB.isPreconnected
  have := isOpenPosMeasure_comap_subtype hB.measurableSet hB.measure_compl hB.measure_ne_zero
  have hN : (0 : ℝ) < (Fintype.card R : ℝ)⁻¹ := inv_pos.2 (Nat.cast_pos.2 Fintype.card_pos)
  have hvol (w : R → ℝ) (r : R) := cellVolumes_comap_subtype (c := c) hB.measurableSet
    hB.measure_compl w r
  obtain ⟨s, hs⟩ := exists_eq_add_const_of_le_cellVolumes
    (μ := (μ : Measure V).comap ((↑) : B → V)) (c := fun r (x : B) ↦ c r x)
    (fun r ↦ (hc r).comp continuous_subtype_val) (m := fun _ ↦ (Fintype.card R : ℝ)⁻¹)
    (fun _ ↦ hN) (fun r ↦ (hvol f r).trans (hf r)) fun r ↦ by
      rw [hvol v r]
      have h := ENNReal.toReal_mono (measure_ne_top _ _) (le_measure_cell hS hc ha hθ r)
      simpa [Measure.real, ENNReal.toReal_inv] using h
  have h0 : s = 0 := by
    have := congrArg (fun w ↦ univ.inf' univ_nonempty w) hs
    simp only [inf'_add_const, hv0, hf0] at this
    linarith
  subst h0
  simpa using hs

/-- **Bounded spread** (Lemma 4.2 of the paper). Weights normalised by `min θ n = 0`
that carry soft cells of mass `1/N` are eventually bounded above. The bound is the spread of the
cost differences on `B`, plus a margin. -/
theorem exists_eventually_le (hS : LimitSetting η y μs μ t) (hc : ∀ r, Continuous (c r))
    (hBk : IsCompact B) (hμB : (μ : Measure V) Bᶜ = 0)
    (ha : SoftCells η y t ε E c θ a (Fintype.card R : ℝ≥0∞)⁻¹)
    (hθ0 : ∀ n, univ.inf' univ_nonempty (θ n) = 0) : ∃ C, ∀ᶠ n in atTop, ∀ r, θ n r ≤ C := by
  -- the largest cost difference, and a bound `K` for it on `B`
  set D : V → ℝ := fun x ↦ univ.sup' univ_nonempty fun p : R × R ↦ c p.2 x - c p.1 x
  have hD : Continuous D :=
    Continuous.finset_sup'_apply univ_nonempty fun p _ ↦ (hc p.2).sub (hc p.1)
  obtain ⟨K, hK⟩ := hBk.bddAbove_image hD.continuousOn
  -- the open neighbourhood `U` of `B` where the differences stay below `K + 1`
  set U : Set V := {x | D x < K + 1}
  have hUc : IsClosed Uᶜ := (isOpen_lt hD continuous_const).isClosed_compl
  have hμU : (μ : Measure V) Uᶜ = 0 := measure_mono_null (compl_subset_compl.2 fun x hx ↦
    (hK (mem_image_of_mem D hx)).trans_lt (lt_add_one K)) hμB
  have hUlim : Tendsto (fun n ↦ (μs n : Measure V) Uᶜ) atTop (𝓝 0) := by
    have h := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hS.tendsto hUc
    rw [hμU] at h
    exact ENNReal.tendsto_nhds_zero.2 fun e he ↦
      (eventually_lt_of_limsup_lt (h.trans_lt he)).mono fun n hn ↦ hn.le
  -- a site with weight above `K + 2` has margin above `1` on `U`
  set β : ℕ → ℝ≥0∞ := fun n ↦ ENNReal.ofReal (Real.exp (-(t n * (1 - ε n)))) +
    (μs n : Measure V) Uᶜ + η n (E n)
  have hβ : Tendsto β atTop (𝓝 0) := by
    have hexp : Tendsto (fun n ↦ ENNReal.ofReal (Real.exp (-(t n * (1 - ε n))))) atTop
        (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      refine ENNReal.tendsto_ofReal (Real.tendsto_exp_atBot.comp ?_)
      refine tendsto_neg_atTop_atBot.comp (hS.tendsto_atTop.atTop_mul_pos one_pos ?_)
      simpa using tendsto_const_nhds.sub ha.tendsto_error
    simpa using (hexp.add hUlim).add ha.tendsto_measure
  have hNpos : (0 : ℝ≥0∞) < (Fintype.card R : ℝ≥0∞)⁻¹ :=
    ENNReal.inv_pos.2 (ENNReal.natCast_ne_top _)
  refine ⟨K + 2, eventually_all.2 fun r ↦ ?_⟩
  filter_upwards [hβ.eventually (gt_mem_nhds hNpos), hS.tendsto_atTop.eventually_ge_atTop 0]
    with n hβn htn
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨r₀, -, hr₀⟩ := univ.exists_mem_eq_inf' univ_nonempty (θ n)
  rw [hθ0 n] at hr₀
  have hpt (ω : Ω n) : a r n ω ≤ ENNReal.ofReal (Real.exp (-(t n * (1 - ε n)))) +
      Uᶜ.indicator 1 (y n ω) + (E n).indicator 1 ω := by
    by_cases hωE : ω ∈ E n
    · rw [indicator_of_mem hωE, Pi.one_apply]
      exact (ha.le_one r n ω).trans le_add_self
    rw [indicator_of_notMem hωE, add_zero]
    by_cases hωU : y n ω ∈ Uᶜ
    · rw [indicator_of_mem hωU, Pi.one_apply]
      exact (ha.le_one r n ω).trans le_add_self
    rw [indicator_of_notMem hωU, add_zero]
    refine (ha.le_exp r n ω hωE).trans (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_))
    have hωU' : D (y n ω) < K + 1 := not_not.1 hωU
    have hDx : c r₀ (y n ω) - c r (y n ω) ≤ D (y n ω) :=
      univ.le_sup' (fun p : R × R ↦ c p.2 (y n ω) - c p.1 (y n ω)) (mem_univ (r, r₀))
    have hm : 1 ≤ margin c (θ n) r (y n ω) := by
      have := envelope_le (c := c) (v := θ n) r₀ (y n ω)
      simp only [margin]
      linarith
    nlinarith
  have hle : (Fintype.card R : ℝ≥0∞)⁻¹ ≤ β n := by
    rw [← ha.lintegral_eq r n]
    calc ∫⁻ ω, a r n ω ∂η n
        ≤ ∫⁻ ω, (ENNReal.ofReal (Real.exp (-(t n * (1 - ε n)))) + Uᶜ.indicator 1 (y n ω) +
            (E n).indicator 1 ω) ∂η n := lintegral_mono hpt
      _ = β n := by
          rw [lintegral_add_right _ (measurable_one.indicator (ha.measurableSet n)),
            lintegral_add_left measurable_const, lintegral_const, measure_univ, mul_one,
            hS.lintegral_indicator_comp hUc.measurableSet,
            lintegral_indicator_one (ha.measurableSet n)]
  exact absurd hβn (not_lt.2 hle)

/-- **Finite-level limit, given bounded spread** (Theorem 4.5 of the paper,
Gram exponents). Under the hypotheses of `eq_of_tendsto`, suppose instead of convergence that
the weights are normalised by `min θ n = 0` and eventually bounded above. Then `θ n → f`. -/
theorem tendsto_of_eventually_le (hS : LimitSetting η y μs μ t) (hc : ∀ r, Continuous (c r))
    (hB : CompactConnectedSupport (μ : Measure V) B)
    (ha : SoftCells η y t ε E c θ a (Fintype.card R : ℝ≥0∞)⁻¹)
    (hbdd : ∃ C, ∀ᶠ n in atTop, ∀ r, θ n r ≤ C) (hθ0 : ∀ n, univ.inf' univ_nonempty (θ n) = 0)
    (hf : ∀ r, (μ : Measure V).real (cell c f r) = (Fintype.card R : ℝ)⁻¹)
    (hf0 : univ.inf' univ_nonempty f = 0) : Tendsto θ atTop (𝓝 f) := by
  obtain ⟨C, hC⟩ := hbdd
  have hIcc : ∀ᶠ n in atTop, θ n ∈ Icc (0 : R → ℝ) fun _ ↦ C := by
    filter_upwards [hC] with n hn
    exact ⟨fun r ↦ (hθ0 n).symm.le.trans (univ.inf'_le (θ n) (mem_univ r)), hn⟩
  refine tendsto_of_subseq_tendsto fun ns hns ↦ ?_
  obtain ⟨w, -, φ, hφ, hlim⟩ :=
    tendsto_subseq_of_frequently_bounded (Metric.isBounded_Icc _ _) (x := θ ∘ ns)
      (hns.eventually hIcc).frequently
  have hnsφ : Tendsto (ns ∘ φ) atTop atTop := hns.comp hφ.tendsto_atTop
  have hw0 : univ.inf' univ_nonempty w = 0 := by
    have hcont : Continuous fun w : R → ℝ ↦ univ.inf' univ_nonempty w :=
      Continuous.finset_inf'_apply univ_nonempty fun r _ ↦ continuous_apply r
    have := (hcont.tendsto w).comp hlim
    simp only [Function.comp_def, hθ0] at this
    exact tendsto_nhds_unique this tendsto_const_nhds
  have hwf : w = f := eq_of_tendsto (hS.comp hnsφ) hc hB (ha.comp hnsφ) hlim hf hw0 hf0
  exact ⟨φ, by rw [← hwf]; exact hlim⟩

/-- **Limit of the Gram exponents** (Theorem 4.5 of the paper, for an
abstract basis). In the setting of Section 4, let `μ` have a compact connected support `B`.
Suppose that the weights `θ n`, normalised by `min θ n = 0`, carry soft cells of mass `1/N`,
and that the closed cells of `f` all have volume `1/N`, with `min f = 0`. Then `θ n → f`. -/
theorem tendsto_of_softCells (hS : LimitSetting η y μs μ t) (hc : ∀ r, Continuous (c r))
    (hB : CompactConnectedSupport (μ : Measure V) B)
    (ha : SoftCells η y t ε E c θ a (Fintype.card R : ℝ≥0∞)⁻¹)
    (hθ0 : ∀ n, univ.inf' univ_nonempty (θ n) = 0)
    (hf : ∀ r, (μ : Measure V).real (cell c f r) = (Fintype.card R : ℝ)⁻¹)
    (hf0 : univ.inf' univ_nonempty f = 0) : Tendsto θ atTop (𝓝 f) :=
  tendsto_of_eventually_le hS hc hB ha
    (exists_eventually_le hS hc hB.isCompact hB.measure_compl ha hθ0) hθ0 hf hf0

/-- **Orthogonality** (Theorem 4.3 of the paper, correlations). Along weights
converging to equal-volume weights `f`, a quantity suppressed by the gap of two distinct sites
tends to zero. With the bound (4.10) this is `𝒞 → I`. -/
theorem tendsto_lintegral_pair (hS : LimitSetting η y μs μ t) (hc : ∀ r, Continuous (c r))
    (hθ : Tendsto θ atTop (𝓝 f)) (hε : Tendsto ε atTop (𝓝 0)) (hE : ∀ n, MeasurableSet (E n))
    (hEη : Tendsto (fun n ↦ η n (E n)) atTop (𝓝 0))
    (hf : ∀ r, (μ : Measure V).real (cell c f r) = (Fintype.card R : ℝ)⁻¹) {r r' : R}
    (hrr' : r ≠ r') {b : ∀ n, Ω n → ℝ≥0∞} (hb1 : ∀ n ω, b n ω ≤ 1)
    (hbe : ∀ n, ∀ ω ∉ E n, b n ω ≤ ENNReal.ofReal (Real.exp
      (-(t n * ((margin c (θ n) r (y n ω) + margin c (θ n) r' (y n ω)) / 2 - ε n))))) :
    Tendsto (fun n ↦ ∫⁻ ω, b n ω ∂η n) atTop (𝓝 0) := by
  have hsum : ∑ r, cellVolumes (μ : Measure V) c f r ≤ (μ : Measure V).real univ := by
    simp only [cellVolumes, hf, sum_const, card_univ, nsmul_eq_mul]
    rw [mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]
    simp [Measure.real]
  exact tendsto_lintegral_zero_of_measure_inter hS hc hθ hε hE hEη hb1 hbe
    (nullTies_of_sum_cellVolumes_le hc hsum hrr')

end Rigidity

end Posture.Balanced
