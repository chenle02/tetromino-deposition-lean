/-
Le Chen. Averaging the fresh child in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripClipVersion
public import TetrominoDeposition.Cell.StripReadbackMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripClip

variable {ρ : Measure Film} [IsProbabilityMeasure ρ] {α : unitInterval}
  {Z : Counts × Bits → ℝ} {B : ℝ}

/-- Both changes of variables use only the distribution of a
measurable test. The tape map need not be a measurable embedding. -/
lemma fresh_mean (hc : MarkedClocks α ρ frames flags) (a l : Time) (v : SlideList)
    (hz : Measurable Z) (f : Film) :
    (∫ x, Z (readChild a l v f x) ∂ρ.map tape) =
      pieceAvg ρ a l (fun e => Z (frames e, flags e)) f := by
  have ht : MeasurePreserving tape ρ (ρ.map tape) := ⟨tape_meas, rfl⟩
  have hm : Measurable (fun x => Z (readChild a l v f x)) :=
    (hz.comp (readChild_meas a l v)).comp measurable_prodMk_left
  let F := fun g => Z (frames (refresh a l f g), flags (refresh a l f g))
  have hf : Measurable F :=
    (hz.comp (frames_meas.prodMk flags_meas)).comp
      ((refresh_mp hc a l).measurable.comp measurable_prodMk_left)
  refine (ramp_pull ht hm.aemeasurable).integral_eq.symm.trans ?_
  refine Eq.trans ?_ (ramp_pull (winds_mp hc (undoSlides v)) hf.aemeasurable).integral_eq
  refine integral_congr_ae (Eventually.of_forall fun g => ?_)
  rw [comp_apply, readChild_tape]
  rfl

lemma centered (hc : MarkedClocks α ρ frames flags) (a l : Time) (v : SlideList)
    (W L : ℕ) (hz : Measurable Z)
    (hb : ∀ᵐ f ∂ρ, |Z (frames f, flags f)| ≤ 2*B)
    (h0 : pieceAvg ρ a l (fun f => Z (frames f, flags f)) =ᵐ[ρ] 0) :
    let μ := ρ.map tape
    let U := fun f => Z ∘ readChild a l v f
    ∀ᵐ f ∂ρ, (∫ x, U f x ∂μ) = 0 ∧ (∫ x, stripAverage W L (U f) x ∂μ) = 0 := by
  intro μ U
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hs : StripInvariant μ W := by
    unfold μ
    rw [← record_tape]
    exact strips_invariant hc W
  filter_upwards [h0, StripReadback.section_bound hc a l v hz hb] with f hf h
  have hm : Measurable (U f) := (hz.comp (readChild_meas a l v)).comp measurable_prodMk_left
  have hi := (row_mem (X := U f) hm h).integrable one_le_two
  have he : (∫ x, U f x ∂μ) = 0 := (fresh_mean hc a l v hz f).trans hf
  exact ⟨he, (stripAverage_integral hs L hi).trans he⟩

end StripClip

end TetrominoDeposition.Cell
