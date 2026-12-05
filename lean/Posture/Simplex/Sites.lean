import Mathlib.Algebra.Order.Antidiag.Pi
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Lattice
import Mathlib.Data.Sym.Card
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Tactic.Linarith

/-!
# The allowed sites

At degree `k`, the monomials `z^α` that span the sections are indexed by the exponent vectors
`α ∈ ℕ^ι` with `|α| = k`. The *allowed sites* are those with a zero entry:
`𝒜_k = {α | |α| = k, min_i α_i = 0}` (equation (2.1) of the paper). There are
`N = C(k+n-1, n-1) - C(k-1, n-1)` of them (equation (2.2)). Coordinate permutations act on the
sites, and weights on the sites are *symmetric* if this action preserves them.

## Main definitions

* `Posture.sites ι k`: the finite set `𝒜_k ⊆ ℕ^ι`.
* `Posture.Site ι k`: the allowed sites as a type, coercing to `ι → ℕ`.
* The action of `Equiv.Perm ι` on `Site ι k`, by `(σ • α) i = α (σ⁻¹ i)`.
* `Posture.Site.IsSymmetric v`: the weights `v` are invariant under permutations.
* `Posture.Site.IsMostBalanced`, `Posture.Site.IsPurePower`: the two extreme classes
  of sites in Proposition 2.7.

## Main statements

* `Posture.card_sites`: the count `N` (equation (2.2)).
* `Posture.Site.IsMostBalanced.exists_smul_eq`, `Posture.Site.IsPurePower.exists_smul_eq`:
  each extreme class is a single orbit.
* The `swap` lemmas: how a transposition acts on the entries of a site.
-/

namespace Posture

variable (ι : Type*) [Fintype ι] [DecidableEq ι]

/-- The allowed sites `𝒜_k = {α ∈ ℕ^ι | |α| = k, min α = 0}` (equation (2.1) of the paper): the
exponent vectors of the degree-`k` monomials that omit at least one variable. -/
def sites (k : ℕ) : Finset (ι → ℕ) :=
  (Finset.univ.piAntidiag k).filter fun α ↦ ∃ i, α i = 0

variable {ι} {k : ℕ}

/-- Membership in `𝒜_k`: degree `k` with a zero entry. -/
theorem mem_sites {α : ι → ℕ} : α ∈ sites ι k ↔ ∑ i, α i = k ∧ ∃ i, α i = 0 := by
  simp [sites]

/-- Membership in `piAntidiag univ k`: degree `k`. -/
theorem mem_piAntidiag_univ {α : ι → ℕ} : α ∈ Finset.univ.piAntidiag k ↔ ∑ i, α i = k := by
  simp

variable (ι k) in
/-- There are `C(k+n-1, n-1)` exponent vectors of degree `k` (stars and bars). -/
theorem card_piAntidiag_univ [Nonempty ι] :
    (Finset.univ.piAntidiag k : Finset (ι → ℕ)).card =
      (k + Fintype.card ι - 1).choose (Fintype.card ι - 1) := by
  have hn := Fintype.card_pos (α := ι)
  rw [← Finset.map_sym_eq_piAntidiag, Finset.card_map, Finset.sym_univ, Finset.card_univ,
    Sym.card_sym_eq_choose, show k + Fintype.card ι - 1 = Fintype.card ι + k - 1 by omega]
  exact Nat.choose_symm_of_eq_add (by omega)

variable (ι k) in
/-- There are `C(k-1, n-1)` exponent vectors of degree `k ≥ 1` with all entries positive:
subtracting `𝟏` matches them with the exponent vectors of degree `k - n`. -/
theorem card_filter_forall_pos [Nonempty ι] [NeZero k] :
    ((Finset.univ.piAntidiag k).filter fun α : ι → ℕ ↦ ∀ i, 0 < α i).card =
      (k - 1).choose (Fintype.card ι - 1) := by
  have hn := Fintype.card_pos (α := ι)
  have hk := NeZero.pos k
  rcases lt_or_ge k (Fintype.card ι) with hlt | hle
  · rw [Nat.choose_eq_zero_of_lt (by omega), Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro α hα hpos
    have := Finset.card_nsmul_le_sum Finset.univ α 1 fun i _ ↦ hpos i
    simp [mem_piAntidiag_univ.1 hα] at this
    omega
  rw [show k - 1 = k - Fintype.card ι + Fintype.card ι - 1 by omega, ← card_piAntidiag_univ,
    eq_comm]
  refine Finset.card_nbij' (fun β i ↦ β i + 1) (fun α i ↦ α i - 1) (fun β hβ ↦ ?_)
    (fun α hα ↦ ?_) (fun β _ ↦ by simp) (fun α hα ↦ funext fun i ↦ ?_)
  · simp only [Finset.coe_filter, Finset.mem_coe, mem_piAntidiag_univ] at hβ ⊢
    simp [Finset.sum_add_distrib, hβ]
    omega
  · simp only [Finset.coe_filter, Finset.mem_coe, mem_piAntidiag_univ] at hα ⊢
    rw [Finset.sum_tsub_distrib _ fun i _ ↦ hα.2 i]
    simp [hα.1]
  · simp only [Finset.coe_filter] at hα
    exact Nat.sub_add_cancel (hα.2 i)

variable (ι k) in
/-- The number of allowed sites, `N = C(k+n-1, n-1) - C(k-1, n-1)` (equation (2.2) of the paper):
subtracting `𝟏` matches the degree-`k` exponent vectors with no zero entry with all
degree-`(k-n)` exponent vectors. -/
theorem card_sites [NeZero k] :
    (sites ι k).card =
      (k + Fintype.card ι - 1).choose (Fintype.card ι - 1) -
        (k - 1).choose (Fintype.card ι - 1) := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp [sites, Fintype.card_eq_zero]
  have hsplit := Finset.card_filter_add_card_filter_not (s := Finset.univ.piAntidiag k)
    (fun α : ι → ℕ ↦ ∀ i, 0 < α i)
  have hsites : sites ι k = (Finset.univ.piAntidiag k).filter fun α ↦ ¬∀ i, 0 < α i := by
    ext α
    simp [sites, Nat.pos_iff_ne_zero]
  rw [hsites, ← card_piAntidiag_univ, ← card_filter_forall_pos]
  omega

/-- At least three coordinates give a nontrivial index type. This is the standing assumption
`n ≥ 3` of the paper, recorded as a `Fact`. -/
instance (priority := 100) nontrivial_of_fact_three_le_card [Fact (3 ≤ Fintype.card ι)] :
    Nontrivial ι :=
  Fintype.one_lt_card_iff_nontrivial.mp (by have := (Fact.out : 3 ≤ Fintype.card ι); omega)

omit [Fintype ι] [DecidableEq ι] in
/-- Numbers within one of each other are `⌊K/m⌋` or `⌊K/m⌋ + 1`, and exactly `K % m` of them are
`⌊K/m⌋ + 1`, where `m` is how many there are and `K` is their sum. -/
theorem div_le_and_card_filter_eq_mod {S : Finset ι} {x : ι → ℕ} (hS : S.Nonempty)
    (hx : ∀ i ∈ S, ∀ j ∈ S, x i ≤ x j + 1) :
    (∀ i ∈ S, (∑ j ∈ S, x j) / S.card ≤ x i ∧ x i ≤ (∑ j ∈ S, x j) / S.card + 1) ∧
      (S.filter fun i ↦ (∑ j ∈ S, x j) / S.card + 1 ≤ x i).card = (∑ j ∈ S, x j) % S.card := by
  obtain ⟨j, hjS, hj⟩ := S.exists_min_image x hS
  have hval (i : ι) (hi : i ∈ S) : x i = x j + if x j + 1 ≤ x i then 1 else 0 := by
    have := hj i hi; have := hx i hi j hjS; split_ifs <;> omega
  have hK : ∑ i ∈ S, x i = (S.filter fun i ↦ x j + 1 ≤ x i).card + S.card * x j := by
    rw [Finset.sum_congr rfl hval, Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul,
      Finset.sum_boole, Nat.cast_id, Nat.add_comm]
  have hc : (S.filter fun i ↦ x j + 1 ≤ x i).card < S.card :=
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨j, hjS, by omega⟩)
  obtain ⟨hq, hr⟩ := (Nat.div_mod_unique hS.card_pos).2 ⟨hK.symm, hc⟩
  rw [hq, hr]
  exact ⟨fun i hi ↦ ⟨hj i hi, hx i hi j hjS⟩, rfl⟩

omit [Fintype ι] [DecidableEq ι] in
/-- How many of some numbers within one of each other equal `v`: `K % m` of them are
`⌊K/m⌋ + 1` and the other `m - K % m` are `⌊K/m⌋`, where `m` is how many there are and `K` is
their sum. -/
theorem card_filter_eq_of_le_add_one {S : Finset ι} {x : ι → ℕ}
    (hx : ∀ i ∈ S, ∀ j ∈ S, x i ≤ x j + 1) (v : ℕ) :
    (S.filter fun i ↦ x i = v).card =
      if v = (∑ j ∈ S, x j) / S.card + 1 then (∑ j ∈ S, x j) % S.card
      else if v = (∑ j ∈ S, x j) / S.card then S.card - (∑ j ∈ S, x j) % S.card else 0 := by
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  obtain ⟨hle, hcard⟩ := div_le_and_card_filter_eq_mod hS hx
  have hsplit := Finset.card_filter_add_card_filter_not (s := S)
    fun i ↦ (∑ j ∈ S, x j) / S.card + 1 ≤ x i
  split_ifs with h1 h2
  · rw [← hcard, h1]
    exact congr_arg _ (Finset.filter_congr fun i hi ↦ by have := hle i hi; omega)
  · rw [Finset.filter_congr (q := fun i ↦ ¬(∑ j ∈ S, x j) / S.card + 1 ≤ x i) fun i hi ↦ by
      have := hle i hi; omega]
    omega
  · exact Finset.card_eq_zero.2 (Finset.filter_eq_empty_iff.2 fun i hi h ↦ by
      have := hle i hi; omega)

variable (ι k) in
/-- The allowed sites as a type. Sites coerce to functions `ι → ℕ`, so `α i` is the exponent of
the `i`-th variable. -/
def Site : Type _ :=
  {α : ι → ℕ // α ∈ sites ι k}

namespace Site

instance : FunLike (Site ι k) ι ℕ where
  coe α := Subtype.val (p := (· ∈ sites ι k)) α
  coe_injective := Subtype.val_injective

instance : Fintype (Site ι k) :=
  inferInstanceAs (Fintype {α : ι → ℕ // α ∈ sites ι k})

instance : DecidableEq (Site ι k) :=
  inferInstanceAs (DecidableEq {α : ι → ℕ // α ∈ sites ι k})

/-- The site given by an exponent vector of `sites ι k`. -/
def mk (α : ι → ℕ) (hα : α ∈ sites ι k) : Site ι k :=
  (⟨α, hα⟩ : {α : ι → ℕ // α ∈ sites ι k})

/-- A site built with `mk` has the given entries. -/
@[simp]
theorem coe_mk (α : ι → ℕ) (hα : α ∈ sites ι k) : ⇑(mk α hα) = α :=
  rfl

/-- The entries of a site form an allowed exponent vector. -/
theorem coe_mem (α : Site ι k) : ⇑α ∈ sites ι k :=
  (α : {α : ι → ℕ // α ∈ sites ι k}).2

/-- Sites with the same entries are equal. -/
@[ext]
theorem ext {α β : Site ι k} (h : ∀ i, α i = β i) : α = β :=
  DFunLike.ext α β h

/-- A site has degree `k`. -/
theorem sum_eq (α : Site ι k) : ∑ i, α i = k :=
  (mem_sites.1 α.coe_mem).1

/-- A site has a zero entry. -/
theorem exists_eq_zero (α : Site ι k) : ∃ i, α i = 0 :=
  (mem_sites.1 α.coe_mem).2

/-- Every entry of a site is at most `k`. -/
theorem apply_le (α : Site ι k) (i : ι) : α i ≤ k :=
  (Finset.single_le_sum (fun j _ ↦ Nat.zero_le (α j)) (Finset.mem_univ i)).trans_eq α.sum_eq

/-- A site of positive degree has a positive entry. -/
theorem exists_pos [NeZero k] (α : Site ι k) : ∃ i, 0 < α i := by
  by_contra h
  simp only [not_exists, not_lt, Nat.le_zero] at h
  have := α.sum_eq
  simp [h] at this
  exact NeZero.ne k this.symm

/-- A site has a maximal entry. -/
theorem exists_forall_le [Nonempty ι] (α : Site ι k) : ∃ i, ∀ j, α j ≤ α i :=
  Finite.exists_max α

/-- At degree zero the only site is `0`. -/
instance : Subsingleton (Site ι 0) :=
  ⟨fun α β ↦ ext fun i ↦ by have := α.apply_le i; have := β.apply_le i; omega⟩

/-- The number of sites is the size of `sites ι k`. -/
theorem card_eq : Fintype.card (Site ι k) = (sites ι k).card :=
  Fintype.card_coe (sites ι k)

/-- There is an allowed site when `n ≥ 2`, for instance `k • e_i`. -/
instance [Nontrivial ι] : Nonempty (Site ι k) := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact ⟨mk (Pi.single i k) (mem_sites.2 ⟨by simp, j, by simp [hij.symm]⟩)⟩

/-! ### Coordinate permutations -/

/-- Coordinate permutations act on the sites by `(σ • α) i = α (σ⁻¹ i)`, so that `σ` maps
`k • e_i` to `k • e_{σ i}`. -/
instance : MulAction (Equiv.Perm ι) (Site ι k) where
  smul σ α := mk (fun i ↦ α (σ⁻¹ i))
    (mem_sites.2 ⟨(Equiv.sum_comp σ⁻¹ ⇑α).trans α.sum_eq, by
      obtain ⟨j, hj⟩ := α.exists_eq_zero
      exact ⟨σ j, by simpa using hj⟩⟩)
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- The permutation action in coordinates. -/
@[simp]
theorem smul_apply (σ : Equiv.Perm ι) (α : Site ι k) (i : ι) : (σ • α) i = α (σ⁻¹ i) :=
  rfl

/-- A transposition moves the `j`-th entry to position `i`. -/
theorem swap_smul_apply_left (α : Site ι k) (i j : ι) : (Equiv.swap i j • α) i = α j := by
  simp [Equiv.swap_inv]

/-- A transposition moves the `i`-th entry to position `j`. -/
theorem swap_smul_apply_right (α : Site ι k) (i j : ι) : (Equiv.swap i j • α) j = α i := by
  simp [Equiv.swap_inv]

/-- A transposition fixes the other entries. -/
theorem swap_smul_apply_of_ne (α : Site ι k) {i j l : ι} (hli : l ≠ i) (hlj : l ≠ j) :
    (Equiv.swap i j • α) l = α l := by
  simp [Equiv.swap_inv, Equiv.swap_apply_of_ne_of_ne hli hlj]

/-- Exchanging two equal entries does not change the site. -/
theorem swap_smul_eq_self {α : Site ι k} {i j : ι} (h : α i = α j) : Equiv.swap i j • α = α := by
  ext l
  by_cases hli : l = i
  · subst hli; simp [h]
  by_cases hlj : l = j
  · subst hlj; simp [h]
  exact swap_smul_apply_of_ne α hli hlj

/-- Weights on the sites are *symmetric* if coordinate permutations preserve them:
`v_{σα} = v_α`. -/
def IsSymmetric (v : Site ι k → ℝ) : Prop :=
  ∀ (σ : Equiv.Perm ι) (α : Site ι k), v (σ • α) = v α

/-- Two sites with the same number of entries of each value lie in one orbit. -/
theorem exists_smul_eq_of_card_fiber_eq {α β : Site ι k}
    (h : ∀ n, (Finset.univ.filter fun i ↦ α i = n).card =
      (Finset.univ.filter fun i ↦ β i = n).card) :
    ∃ σ : Equiv.Perm ι, σ • α = β := by
  obtain ⟨σ, hσ⟩ : ∃ σ : Equiv.Perm ι, ∀ i, β (σ i) = α i :=
    ⟨Equiv.ofFiberEquiv (f := ⇑α) (g := ⇑β) fun n ↦ Fintype.equivOfCardEq (by
      rw [Fintype.card_subtype, Fintype.card_subtype, h]), Equiv.ofFiberEquiv_map _⟩
  exact ⟨σ, ext fun l ↦ by simp [← hσ]⟩

/-- A unit of exponent can be moved from a positive entry `i` to an entry `j` without leaving
the allowed sites, provided a zero entry `ℓ` is untouched. -/
theorem exists_add_single_eq {α : Site ι k} {i j ℓ : ι} (hi : 0 < α i) (hℓ : α ℓ = 0)
    (hℓi : ℓ ≠ i) (hℓj : ℓ ≠ j) : ∃ β : Site ι k, ⇑β + Pi.single i 1 = ⇑α + Pi.single j 1 := by
  have hle (l : ι) : (Pi.single i 1 : ι → ℕ) l ≤ α l + (Pi.single j 1 : ι → ℕ) l := by
    rcases eq_or_ne l i with rfl | hl
    · simp only [Pi.single_eq_same]; omega
    · simp [Pi.single_apply, hl]
  refine ⟨mk (fun l ↦ α l + (Pi.single j 1 : ι → ℕ) l - (Pi.single i 1 : ι → ℕ) l)
    (mem_sites.2 ⟨?_, ℓ, by simp [hℓ, hℓi, hℓj]⟩), funext fun l ↦ ?_⟩
  · rw [Finset.sum_tsub_distrib _ fun l _ ↦ hle l, Finset.sum_add_distrib, α.sum_eq]
    simp
  · exact Nat.sub_add_cancel (hle l)

/-- Moving a unit of exponent from an entry to one smaller by at least two lowers the sum of
squares of the entries. -/
theorem sum_sq_lt_of_add_single {α β : Site ι k} {i j : ι} (hij : α j + 2 ≤ α i)
    (hβ : ⇑β + Pi.single i 1 = ⇑α + Pi.single j 1) : ∑ l, β l ^ 2 < ∑ l, α l ^ 2 := by
  have hne : i ≠ j := by rintro rfl; omega
  have hsplit (f : ι → ℕ) : ∑ l, f l = f i + (f j + ∑ l ∈ (Finset.univ.erase i).erase j, f l) := by
    rw [Finset.add_sum_erase _ _ (by simp [hne.symm]), Finset.add_sum_erase _ _ (by simp)]
  have hrest : ∀ l ∈ (Finset.univ.erase i).erase j, β l ^ 2 = α l ^ 2 := fun l hl ↦ by
    simp only [Finset.mem_erase] at hl
    simpa [hl.1, hl.2.1] using congr_fun hβ l
  have hi := congr_fun hβ i
  have hj := congr_fun hβ j
  simp [hne, hne.symm] at hi hj
  rw [hsplit (β · ^ 2), hsplit (α · ^ 2), Finset.sum_congr rfl hrest]
  nlinarith

/-! ### The extreme classes of Proposition 2.7 -/

/-- A site is *most balanced* if deleting one of its zero entries leaves entries within one of
each other. -/
def IsMostBalanced (α : Site ι k) : Prop :=
  ∃ l, α l = 0 ∧ ∀ i j, i ≠ l → j ≠ l → α i ≤ α j + 1

/-- A site is a *pure power* `k • e_i` if all its entries but one vanish. -/
def IsPurePower (α : Site ι k) : Prop :=
  ∃ i, ∀ j, j ≠ i → α j = 0

/-- A site that is not most balanced has, away from any of its zeros, two entries that differ by
at least two. -/
theorem exists_add_two_le_of_not_isMostBalanced {α : Site ι k} (h : ¬α.IsMostBalanced) {ℓ : ι}
    (hℓ : α ℓ = 0) : ∃ i j, i ≠ ℓ ∧ j ≠ ℓ ∧ α j + 2 ≤ α i := by
  simp only [IsMostBalanced, not_exists, not_and, not_forall, not_le] at h
  obtain ⟨i, j, hi, hj, hlt⟩ := h ℓ hℓ
  exact ⟨i, j, hi, hj, hlt⟩

/-- A site that is not a pure power has a positive entry away from any given index. -/
theorem exists_pos_of_not_isPurePower {α : Site ι k} (h : ¬α.IsPurePower) (i : ι) :
    ∃ j, j ≠ i ∧ 0 < α j := by
  simp only [IsPurePower, not_exists, not_forall] at h
  obtain ⟨j, hj, hne⟩ := h i
  exact ⟨j, hj, Nat.pos_of_ne_zero hne⟩

/-- How many entries of a most balanced site equal `v`: the deleted zero, and the balanced split
of `k` into `n - 1` parts. -/
theorem IsMostBalanced.card_fiber {α : Site ι k} (hα : α.IsMostBalanced) (v : ℕ) :
    (Finset.univ.filter fun i ↦ α i = v).card = (if 0 = v then 1 else 0) +
      if v = k / (Fintype.card ι - 1) + 1 then k % (Fintype.card ι - 1)
      else if v = k / (Fintype.card ι - 1) then
        Fintype.card ι - 1 - k % (Fintype.card ι - 1) else 0 := by
  obtain ⟨l, hl, hbal⟩ := hα
  have hsum := α.sum_eq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ l), hl, zero_add] at hsum
  rw [Finset.card_filter, ← Finset.add_sum_erase _ _ (Finset.mem_univ l), ← Finset.card_filter,
    card_filter_eq_of_le_add_one (fun i hi j hj ↦ hbal i j (Finset.ne_of_mem_erase hi)
      (Finset.ne_of_mem_erase hj)), hsum, Finset.card_erase_of_mem (Finset.mem_univ l),
    Finset.card_univ, hl]

/-- Most balanced sites have the same number of entries of each value: one zero is deleted,
and the remaining `n - 1` entries are the balanced split of `k`. -/
theorem IsMostBalanced.card_fiber_eq {α β : Site ι k} (hα : α.IsMostBalanced)
    (hβ : β.IsMostBalanced) (n : ℕ) :
    (Finset.univ.filter fun i ↦ α i = n).card = (Finset.univ.filter fun i ↦ β i = n).card := by
  rw [hα.card_fiber, hβ.card_fiber]

/-- Permutations map most balanced sites to most balanced sites. -/
theorem IsMostBalanced.smul {α : Site ι k} (h : α.IsMostBalanced) (σ : Equiv.Perm ι) :
    (σ • α).IsMostBalanced := by
  obtain ⟨l, hl, hbal⟩ := h
  refine ⟨σ l, by simpa using hl, fun i j hi hj ↦ ?_⟩
  simp only [smul_apply]
  exact hbal _ _ (fun h ↦ hi (by rw [← h]; simp)) (fun h ↦ hj (by rw [← h]; simp))

/-- Permutations preserve the most balanced sites. -/
theorem isMostBalanced_smul_iff (σ : Equiv.Perm ι) (α : Site ι k) :
    (σ • α).IsMostBalanced ↔ α.IsMostBalanced :=
  ⟨fun h ↦ by simpa using h.smul σ⁻¹, fun h ↦ h.smul σ⟩

/-- Permutations preserve the pure powers. -/
theorem isPurePower_smul_iff (σ : Equiv.Perm ι) (α : Site ι k) :
    (σ • α).IsPurePower ↔ α.IsPurePower := by
  constructor
  · rintro ⟨i, hi⟩
    refine ⟨σ⁻¹ i, fun j hj ↦ ?_⟩
    simpa using hi (σ j) fun h ↦ hj (by rw [← h]; simp)
  · rintro ⟨i, hi⟩
    refine ⟨σ i, fun j hj ↦ ?_⟩
    simpa using hi (σ⁻¹ j) fun h ↦ hj (by rw [← h]; simp)

/-- The most balanced sites form a single orbit. -/
theorem IsMostBalanced.exists_smul_eq {α β : Site ι k} (hα : α.IsMostBalanced)
    (hβ : β.IsMostBalanced) : ∃ σ : Equiv.Perm ι, σ • α = β :=
  exists_smul_eq_of_card_fiber_eq (hα.card_fiber_eq hβ)

/-- The nonzero entry of a pure power is `k`. -/
theorem apply_eq_of_forall_ne_eq_zero {α : Site ι k} {i : ι} (h : ∀ j, j ≠ i → α j = 0) :
    α i = k := by
  have := α.sum_eq
  rwa [Finset.sum_eq_single_of_mem i (Finset.mem_univ i) fun l _ hl ↦ h l hl] at this

/-- If one entry of a site is `k`, all the other entries vanish. -/
theorem apply_eq_zero_of_apply_eq {α : Site ι k} {i j : ι} (h : α i = k) (hj : j ≠ i) :
    α j = 0 := by
  have hsum := α.sum_eq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), h] at hsum
  exact Finset.sum_eq_zero_iff.1 (by omega) j (Finset.mem_erase.2 ⟨hj, Finset.mem_univ j⟩)

/-- A site with an entry equal to `k` is a pure power. -/
theorem isPurePower_of_apply_eq {α : Site ι k} {i : ι} (h : α i = k) : α.IsPurePower :=
  ⟨i, fun _ hj ↦ apply_eq_zero_of_apply_eq h hj⟩

/-- The pure powers form a single orbit. -/
theorem IsPurePower.exists_smul_eq {α β : Site ι k} (hα : α.IsPurePower) (hβ : β.IsPurePower) :
    ∃ σ : Equiv.Perm ι, σ • α = β := by
  obtain ⟨i, hi⟩ := hα
  obtain ⟨j, hj⟩ := hβ
  refine ⟨Equiv.swap i j, ext fun l ↦ ?_⟩
  rcases eq_or_ne l j with rfl | hlj
  · rw [swap_smul_apply_right, apply_eq_of_forall_ne_eq_zero hi, apply_eq_of_forall_ne_eq_zero hj]
  rw [hj l hlj]
  rcases eq_or_ne l i with rfl | hli
  · rw [swap_smul_apply_left, hi j hlj.symm]
  · rw [swap_smul_apply_of_ne α hli hlj, hi l hli]

/-- Most balanced sites exist when `n ≥ 2`: a site minimising the sum of squares of its
entries is most balanced. -/
theorem exists_isMostBalanced [Nontrivial ι] : ∃ α : Site ι k, α.IsMostBalanced := by
  obtain ⟨α, hα⟩ := Finite.exists_min fun α : Site ι k ↦ ∑ l, α l ^ 2
  refine ⟨α, by_contra fun h ↦ ?_⟩
  obtain ⟨ℓ, hℓ⟩ := α.exists_eq_zero
  obtain ⟨i, j, hi, hj, hij⟩ := exists_add_two_le_of_not_isMostBalanced h hℓ
  obtain ⟨β, hβ⟩ := exists_add_single_eq (by omega) hℓ hi.symm hj.symm
  exact (sum_sq_lt_of_add_single hij hβ).not_ge (hα β)

/-- Pure powers exist when `n ≥ 2`. -/
theorem exists_isPurePower [Nontrivial ι] : ∃ α : Site ι k, α.IsPurePower := by
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  exact ⟨mk (Pi.single i k) (mem_sites.2 ⟨by simp, j, by simp [hij.symm]⟩), i,
    fun l hl ↦ by simp [hl]⟩

end Site

end Posture
