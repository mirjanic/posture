import Posture.Laguerre.Basic

/-!
# Changes of cost convention

Multiplying all costs and weights by the same positive scalar, and adding the same function
of the source point to every cost, preserves the cells. Envelopes transform by the same
affine rule and margins only by the scalar. These identities apply to costs between distinct
site and source spaces. In particular they implement the paper's polar dictionary
`2x·y = (2/n)(1 - ⟨m,𝔫⟩)` without identifying the two boundaries.

Composing costs with a source map pulls cells back. Their volumes and null overlaps agree
with those in the target coordinates when the source measure is pushed forward. This
requires measurability of the map and target cells, with no injectivity assumption.
-/

open MeasureTheory Set

namespace Posture.Laguerre

variable {X A : Type*} {c : A → X → ℝ} {v : A → ℝ} {scale : ℝ}

/-- A site-dependent cost intercept is absorbed by subtracting it from the weights. -/
theorem cell_add_site (d : A → ℝ) (a : A) :
    cell (fun a x ↦ c a x + d a) (fun a ↦ v a - d a) a = cell c v a := by
  ext x
  simp only [mem_cell]
  constructor <;> intro h b <;> linarith [h b]

/-- Absorbing a site intercept leaves the entire envelope unchanged. -/
theorem envelope_add_site (d : A → ℝ) (x : X) :
    envelope (fun a x ↦ c a x + d a) (fun a ↦ v a - d a) x = envelope c v x := by
  unfold envelope
  congr 1
  funext a; ring

/-- A site intercept absorbed in the weights leaves every margin unchanged. -/
theorem margin_add_site (d : A → ℝ) (a : A) (x : X) :
    margin (fun a x ↦ c a x + d a) (fun a ↦ v a - d a) a x = margin c v a x := by
  rw [margin, envelope_add_site, margin]
  ring

/-- Cell volumes are preserved when site intercepts are absorbed in the weights. -/
theorem cellVolumes_add_site [MeasurableSpace X] (μ : Measure X) (d : A → ℝ) :
    cellVolumes μ (fun a x ↦ c a x + d a) (fun a ↦ v a - d a) = cellVolumes μ c v := by
  funext a
  simp only [cellVolumes, cell_add_site]

/-- A common source term and positive rescaling leave the closed cells unchanged. -/
theorem cell_mul_add_common (hscale : 0 < scale) (b : X → ℝ) (a : A) :
    cell (fun a x ↦ scale * c a x + b x) (fun a ↦ scale * v a) a = cell c v a := by
  ext x
  simp only [mem_cell]
  constructor <;> intro h d <;> nlinarith [h d]

/-- The envelope follows the affine change of cost convention. -/
theorem envelope_mul_add_common [Finite A] [Nonempty A] (hscale : 0 < scale)
    (b : X → ℝ) (x : X) :
    envelope (fun a x ↦ scale * c a x + b x) (fun a ↦ scale * v a) x =
      scale * envelope c v x + b x := by
  obtain ⟨a, ha⟩ := exists_eq_envelope (c := c) (v := v) x
  have hx : x ∈ cell (fun a x ↦ scale * c a x + b x) (fun a ↦ scale * v a) a :=
    (cell_mul_add_common hscale b a).symm ▸ mem_cell_iff_eq_envelope.2 ha
  rw [envelope_eq_of_mem_cell hx, ← ha]
  ring

/-- The common source term cancels from margins; only the positive scale remains. -/
theorem margin_mul_add_common [Finite A] [Nonempty A] (hscale : 0 < scale)
    (b : X → ℝ) (a : A) (x : X) :
    margin (fun a x ↦ scale * c a x + b x) (fun a ↦ scale * v a) a x =
      scale * margin c v a x := by
  rw [margin, envelope_mul_add_common hscale, margin]
  ring

/-- Cell volumes are unchanged for every source measure under the same cost change. -/
theorem cellVolumes_mul_add_common [MeasurableSpace X] (μ : Measure X)
    (hscale : 0 < scale) (b : X → ℝ) :
    cellVolumes μ (fun a x ↦ scale * c a x + b x) (fun a ↦ scale * v a) =
      cellVolumes μ c v := by
  funext a
  simp only [cellVolumes, cell_mul_add_common hscale]

section ChangeSource

variable {Y : Type*} {d : A → Y → ℝ}

/-- Composing costs with a source map pulls every closed cell back by that map. -/
theorem cell_comp (T : X → Y) (a : A) :
    cell (fun a x ↦ d a (T x)) v a = T ⁻¹' cell d v a := by
  rfl

/-- The lower envelope commutes with a change of source coordinates. -/
theorem envelope_comp (T : X → Y) (x : X) :
    envelope (fun a x ↦ d a (T x)) v x = envelope d v (T x) := by
  rfl

/-- The margins commute with a change of source coordinates. -/
theorem margin_comp (T : X → Y) (a : A) (x : X) :
    margin (fun a x ↦ d a (T x)) v a x = margin d v a (T x) := by
  rfl

variable [MeasurableSpace X] [MeasurableSpace Y] {μ : Measure X} {T : X → Y}

/-- Changing source coordinates preserves cell volumes when the measure is pushed forward.
The source map need not be injective or surjective, and the measure need not be finite. -/
theorem cellVolumes_map (hT : Measurable T) (hd : ∀ a, MeasurableSet (cell d v a)) :
    cellVolumes (μ.map T) d v = cellVolumes μ (fun a x ↦ d a (T x)) v := by
  funext a
  simpa only [cellVolumes, cell_comp] using map_measureReal_apply (μ := μ) hT (hd a)

/-- Null overlaps are preserved by composing costs and pushing the source measure forward. -/
theorem nullTies_map_iff (hT : Measurable T) (hd : ∀ a, MeasurableSet (cell d v a)) :
    NullTies (μ.map T) d v ↔ NullTies μ (fun a x ↦ d a (T x)) v := by
  unfold NullTies
  have hmap (a b : A) := Measure.map_apply (μ := μ) hT ((hd a).inter (hd b))
  simp only [hmap, cell_comp, preimage_inter]

end ChangeSource

end Posture.Laguerre
