/-
Le Chen. Translated strip differences on the original film. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripReadbackMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripReadback

private lemma section_meas {V : Film → Catalogue → ℝ}
    (hm : Measurable (uncurry V)) (f : Film) : Measurable (V f) :=
  hm.comp (show Measurable (fun x : Catalogue => (f,x)) from measurable_prodMk_left)

theorem stripReadback : StripReadback := by
  intro a l v hv α ρ _ hc μ X Y W L B Z _hw _hb hz hZ U V D
  have ht : MeasurePreserving tape ρ μ := ⟨tape_meas, rfl⟩
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have hs : StripInvariant μ W := by
    unfold μ
    rw [← record_tape]
    exact strips_invariant hc W
  have hy : Measurable Y := tape_meas.comp ((winds_mp hc v).measurable.comp (late_meas a))
  have hm : Measurable (uncurry V) := average_meas a l v W L hz
  have hV := section_meas (V := V) hm
  have hb : ∀ᵐ f ∂ρ, (∀ᵐ x ∂μ, |U f x| ≤ 2*B) ∧ (∀ᵐ x ∂μ, |V f x| ≤ 2*B) := by
    filter_upwards [section_bound hc a l v hz hZ] with f hf
    exact ⟨hf, stripAverage_bound (X := U f) hs L hf⟩
  refine ⟨hm, hb, fun i => ?_⟩
  have hd : Measurable (D i) :=
    (mean_meas (μ := μ) (V := V) (Y := Y) hm hy (throughStrip W i)).sub
      (mean_meas (μ := μ) (V := V) (Y := Y) hm hy (throughStrip W (i-1)))
  have he (f g : Film) : D i (X f g) = stripDiff μ W (V f) i (tape g) := by
    have eqrow (S : Set ℤ) : rowMean μ S (V (X f g)) (Y (X f g)) =
        rowMean μ S (V f) (tape g) := row_read ht hv a W L Z f g S hV
    unfold D stripDiff
    rw [eqrow, eqrow]
  refine ⟨hd, he, ?_⟩
  filter_upwards [hb] with f hf
  exact ⟨V f, hV f, hf.2, Eventually.of_forall (he f)⟩

end TetrominoDeposition.Cell
