import Posture.Laguerre.Basic

/-!
# Sparse min-plus changes of costs

A change of section basis expresses each original cost as the minimum of shifted
good costs. Zero coefficients are represented by a support relation, rather than
by pretending that every matrix entry has a finite valuation. The row weights
are the maxima of good weights minus coefficient heights.

The contact identity and the strict-permutation theorem are pointwise statements
on an arbitrary source. They require no measure, topology or symmetry.
-/

open Set

namespace Posture.Laguerre.MinPlus

variable {X A J : Type*}

/-- The original costs obtained by a sparse min-plus combination of good costs. -/
noncomputable def sparseCost (R : A → J → Prop) (q : J → X → ℝ)
    (ℓ : A → J → ℝ) (a : A) (x : X) : ℝ :=
  ⨅ j : {j : J // R a j}, q j x + ℓ a j

/-- The maximum of `f j - ℓ a j` over the nonzero entries of one row. -/
noncomputable def rowWeight (R : A → J → Prop) (f : J → ℝ)
    (ℓ : A → J → ℝ) (a : A) : ℝ :=
  -⨅ j : {j : J // R a j}, ℓ a j - f j

section Finite

variable [Finite J] {R : A → J → Prop} {q : J → X → ℝ}
variable {f : J → ℝ} {ℓ : A → J → ℝ}

/-- A supported term bounds the sparse cost from above. -/
theorem sparseCost_le {a : A} {j : J} (hR : R a j) (x : X) :
    sparseCost R q ℓ a x ≤ q j x + ℓ a j := by
  change (⨅ b : {b : J // R a b}, q b x + ℓ a b) ≤ q j x + ℓ a j
  exact ciInf_le (Set.finite_range _).bddBelow (⟨j, hR⟩ : {b : J // R a b})

/-- A nonempty finite row attains its sparse minimum. -/
theorem exists_sparseCost_eq (a : A) (hR : ∃ j, R a j) (x : X) :
    ∃ j, R a j ∧ q j x + ℓ a j = sparseCost R q ℓ a x := by
  obtain ⟨j₀, hj₀⟩ := hR
  have : Nonempty {j : J // R a j} := ⟨⟨j₀, hj₀⟩⟩
  obtain ⟨j, hj⟩ := Finite.ciInf_mem (fun j : {j : J // R a j} ↦ q j x + ℓ a j)
  exact ⟨j, j.2, hj⟩

/-- Every supported coefficient height satisfies the row-weight inequality. -/
theorem le_rowWeight {a : A} {j : J} (hR : R a j) :
    f j - ℓ a j ≤ rowWeight R f ℓ a := by
  have hle : (⨅ b : {b : J // R a b}, ℓ a b - f b) ≤ ℓ a j - f j :=
    ciInf_le (Set.finite_range _).bddBelow (⟨j, hR⟩ : {b : J // R a b})
  change f j - ℓ a j ≤ -(⨅ b : {b : J // R a b}, ℓ a b - f b)
  linarith

/-- A nonempty finite row attains its maximum weight. -/
theorem exists_rowWeight_eq (a : A) (hR : ∃ j, R a j) :
    ∃ j, R a j ∧ f j - ℓ a j = rowWeight R f ℓ a := by
  obtain ⟨j₀, hj₀⟩ := hR
  have : Nonempty {j : J // R a j} := ⟨⟨j₀, hj₀⟩⟩
  obtain ⟨j, hj⟩ := Finite.ciInf_mem (fun j : {j : J // R a j} ↦ ℓ a j - f j)
  refine ⟨j, j.2, ?_⟩
  change f j - ℓ a j = -(⨅ b : {b : J // R a b}, ℓ a b - f b)
  linarith

/-- A supported column attains its row maximum. -/
def rowContact (a : A) (j : J) : Prop :=
  R a j ∧ rowWeight R f ℓ a + ℓ a j = f j

/-- Every shifted sparse row lies above the good envelope. -/
theorem envelope_le_sparseCost_add_rowWeight (a : A) (hR : ∃ j, R a j) (x : X) :
    envelope q f x ≤ sparseCost R q ℓ a x + rowWeight R f ℓ a := by
  obtain ⟨j, hj, heq⟩ := exists_sparseCost_eq (q := q) (ℓ := ℓ) a hR x
  linarith [envelope_le (c := q) (v := f) j x, le_rowWeight (f := f) (ℓ := ℓ) hj]

/-- A row touches the good envelope exactly in the union of the good cells
whose columns attain the row maximum. This is equality of sets, including ties. -/
theorem sparseCost_add_rowWeight_eq_envelope_iff [Nonempty J]
    (a : A) (hR : ∃ j, R a j) (x : X) :
    sparseCost R q ℓ a x + rowWeight R f ℓ a = envelope q f x ↔
      ∃ j, rowContact (R := R) (f := f) (ℓ := ℓ) a j ∧ x ∈ cell q f j := by
  constructor
  · intro h
    obtain ⟨j, hj, heq⟩ := exists_sparseCost_eq (q := q) (ℓ := ℓ) a hR x
    refine ⟨j, ⟨hj, ?_⟩, mem_cell_iff_eq_envelope.mpr ?_⟩
    · linarith [envelope_le (c := q) (v := f) j x,
        le_rowWeight (f := f) (ℓ := ℓ) hj]
    · linarith [envelope_le (c := q) (v := f) j x,
        le_rowWeight (f := f) (ℓ := ℓ) hj]
  · rintro ⟨j, ⟨hj, hweight⟩, hcell⟩
    linarith [envelope_le_sparseCost_add_rowWeight (q := q) (f := f) (ℓ := ℓ) a hR x,
      sparseCost_le (q := q) (ℓ := ℓ) hj x, mem_cell_iff_eq_envelope.mp hcell]

/-- The row contact locus is a union of whole good cells. -/
theorem contact_set_eq_iUnion [Nonempty J] (a : A) (hR : ∃ j, R a j) :
    {x | sparseCost R q ℓ a x + rowWeight R f ℓ a = envelope q f x} =
      ⋃ j, ⋃ (_ : rowContact (R := R) (f := f) (ℓ := ℓ) a j), cell q f j := by
  ext x
  simpa only [mem_ofPred_eq, mem_iUnion, exists_prop] using
    sparseCost_add_rowWeight_eq_envelope_iff (q := q) (f := f) (ℓ := ℓ) a hR x

/-- Contact with the good envelope implies membership in the original cell,
even if the contacts do not form a matching. -/
theorem contact_set_subset_cell (hR : ∀ a, ∃ j, R a j) (a : A) :
    {x | sparseCost R q ℓ a x + rowWeight R f ℓ a = envelope q f x} ⊆
      cell (sparseCost R q ℓ) (rowWeight R f ℓ) a := by
  intro x hx b
  exact hx.le.trans
    (envelope_le_sparseCost_add_rowWeight (q := q) (f := f) (ℓ := ℓ) b (hR b) x)

/-- Strict row dominance makes exactly one column touch the row maximum. -/
theorem rowContact_iff_eq_of_strict {a : A} {j₀ : J} (hj₀ : R a j₀)
    (hstrict : ∀ j, R a j → j ≠ j₀ → f j - ℓ a j < f j₀ - ℓ a j₀) (j : J) :
    rowContact (R := R) (f := f) (ℓ := ℓ) a j ↔ j = j₀ := by
  obtain ⟨b, hb, heq⟩ := exists_rowWeight_eq (f := f) (ℓ := ℓ) a ⟨j₀, hj₀⟩
  have hb₀ : b = j₀ := by
    by_contra hne
    linarith [hstrict b hb hne, le_rowWeight (f := f) (ℓ := ℓ) hj₀]
  constructor
  · rintro ⟨hj, hcontact⟩
    by_contra hne
    linarith [hstrict j hj hne, hb₀ ▸ heq]
  · rintro rfl
    refine ⟨hj₀, ?_⟩
    linarith [hb₀ ▸ heq]

/-- A bijection of the unique row contacts preserves the whole envelope. -/
theorem envelope_eq_of_matching [Finite A] [Nonempty J] (π : A ≃ J)
    (hmatch : ∀ a j, rowContact (R := R) (f := f) (ℓ := ℓ) a j ↔ j = π a)
    (x : X) :
    envelope (sparseCost R q ℓ) (rowWeight R f ℓ) x = envelope q f x := by
  have hR : ∀ a, ∃ j, R a j := fun a ↦ ⟨π a, ((hmatch a (π a)).mpr rfl).1⟩
  have : Nonempty A := ⟨π.symm (Classical.choice (inferInstance : Nonempty J))⟩
  refine le_antisymm ?_ (le_ciInf fun a ↦
    envelope_le_sparseCost_add_rowWeight (q := q) (f := f) (ℓ := ℓ) a (hR a) x)
  obtain ⟨j, hj⟩ := exists_eq_envelope (c := q) (v := f) x
  have hcontact := (hmatch (π.symm j) j).mpr (π.apply_symm_apply j).symm
  linarith [envelope_le (c := sparseCost R q ℓ) (v := rowWeight R f ℓ) (π.symm j) x,
    sparseCost_le (q := q) (ℓ := ℓ) hcontact.1 x, hcontact.2]

/-- A bijection of unique row contacts identifies the closed cells exactly. -/
theorem cell_eq_of_matching [Finite A] [Nonempty J] (π : A ≃ J)
    (hmatch : ∀ a j, rowContact (R := R) (f := f) (ℓ := ℓ) a j ↔ j = π a)
    (a : A) : cell (sparseCost R q ℓ) (rowWeight R f ℓ) a = cell q f (π a) := by
  have : Nonempty A := ⟨a⟩
  ext x
  rw [mem_cell_iff_eq_envelope, envelope_eq_of_matching π hmatch x,
    sparseCost_add_rowWeight_eq_envelope_iff a ⟨π a, ((hmatch a (π a)).mpr rfl).1⟩ x]
  simp only [hmatch, exists_eq_left]

/-- The explicit strict coefficient inequalities imply equality of envelopes. -/
theorem envelope_eq_of_strictMatching [Finite A] [Nonempty J] (π : A ≃ J)
    (hR : ∀ a, R a (π a))
    (hstrict : ∀ a j, R a j → j ≠ π a →
      f j - ℓ a j < f (π a) - ℓ a (π a)) (x : X) :
    envelope (sparseCost R q ℓ) (rowWeight R f ℓ) x = envelope q f x := by
  exact envelope_eq_of_matching π
    (fun a j ↦ rowContact_iff_eq_of_strict (hR a) (hstrict a) j) x

/-- The explicit strict coefficient inequalities identify every closed cell. -/
theorem cell_eq_of_strictMatching [Finite A] [Nonempty J] (π : A ≃ J)
    (hR : ∀ a, R a (π a))
    (hstrict : ∀ a j, R a j → j ≠ π a →
      f j - ℓ a j < f (π a) - ℓ a (π a)) (a : A) :
    cell (sparseCost R q ℓ) (rowWeight R f ℓ) a = cell q f (π a) := by
  exact cell_eq_of_matching π
    (fun a j ↦ rowContact_iff_eq_of_strict (hR a) (hstrict a) j) a

end Finite

end Posture.Laguerre.MinPlus
