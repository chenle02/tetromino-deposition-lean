/- Le Chen. Square V.3. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCylinder.Nested

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.AnchorCylinder
open Graphical Shells Anchor Exchange Cuts Refill AnchorTestCount
open Shells.Variables (Scales)
universe u

namespace LocalPrice

open Cell Cell.Competition Cell.BoxRedraw
variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {m n : Counts} {J : Set ℤ} {a b : Time}

variable {l r s t : ℝ} {δ : ℝ≥0∞}

/-- Transfer a uniform section bound for a measurable test to one
piece of an already redrawn time strip. The first exterior is fixed
before the piece prices are formed. -/
lemma in_strip (hc : Clocks P N) (hl : l ≤ r) (hr : r ≤ 0) (hs : s ≤ t)
    (ht : t ≤ 0) (hi : Icc s t ⊆ Icc l r) {A : Set Counts} (hA : MeasurableSet A)
    (hb : ∀ m : Counts, good m →
      ∃ E : Set Ω, P E ≤ δ ∧ ∀ y ∉ E, ∀ n, Splice n m (N y) s t → n ∉ A) :
    ∀ᵐ x ∂P, P {y | strip N l r (x,y) ∈ A} ≤ δ := by
  obtain ⟨hm,he,_⟩ := strip_law hc hs ht
  filter_upwards [nested_strip hc hl hr hs ht hi,
    Measure.ae_ae_of_ae_prod (strip_law hc hl hr).2.2] with x hx hg
  let f := mix univ (-r).toNNReal (-l).toNNReal (N x)
  have hf : Measurable f := countsOf_meas.comp ((raw_meas _ _ _).comp measurable_prodMk_left)
  have hF := hf hA
  have hkey : P {y | strip N l r (x,y) ∈ A} =
      (P.prod P) (strip N s t ⁻¹' (f ⁻¹' A)) := by
    rw [← Measure.map_apply hm hF,he,Measure.map_apply hc.1 hF]
    rfl
  rw [hkey,Measure.prod_apply (hm hF)]
  refine (lintegral_mono_ae (g := fun _ => δ) ?_).trans (by simp)
  filter_upwards [Measure.ae_ae_of_ae_prod hx,hg] with y hy hy'
  obtain ⟨E,hE,ho⟩ := hb _ hy'.1
  refine (measure_mono_ae ?_).trans hE
  filter_upwards [hy] with z hz
  exact fun h => by_contra fun hne => ho z hne _ hz h

end LocalPrice

end TetrominoDeposition.Sh.AnchorCylinder
