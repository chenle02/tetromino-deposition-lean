/-
Le Chen. Square-integrable sections and exact recovery on the original child. Book, Chapter
14.
-/
module

public import TetrominoDeposition.Cell.StripRampMoment
public import TetrominoDeposition.Cell.StripRefreshClosure
public import TetrominoDeposition.Cell.PieceSections

@[expose] public section
noncomputable section

open MeasureTheory Function

namespace TetrominoDeposition.Cell

open Chord Graphical

theorem stripRamp : StripRamp := by
  intro T u b m z q Φ
  have hΦ : Measurable Φ := rampReader_meas T u b m z q
  refine ⟨hΦ, rampReader_eq T u b m z q, ?_⟩
  intro α ρ _ hc μ Y
  have hy : MemLp Y 2 ρ := rampReader_two hc T u b m z q
  refine ⟨hy, ?_⟩
  intro a l v R G
  obtain ⟨hr, sec, law, read, recover, _, ready⟩ := stripRefresh α ρ hc a l v
  have hg : Measurable (uncurry G) := hΦ.comp hr
  have iden (f g : Film) : G f (tape g) = Y (refreshChild a l v f g) :=
    congrArg Φ (read f g)
  have ht : MeasurePreserving tape ρ μ := ⟨tape_meas, rfl⟩
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff tape_meas.aemeasurable).mpr inferInstance
  have joint : MemLp (uncurry G) 2 (ρ.prod μ) := by
    have hp := (MeasurePreserving.id ρ).prod ht
    rw [← hp.map_eq, memLp_map_measure_iff hg.aestronglyMeasurable hp.measurable.aemeasurable]
    exact (hy.comp_measurePreserving law).ae_eq (Filter.Eventually.of_forall fun p =>
      (iden p.1 p.2).symm)
  refine ⟨hg, fun f => hΦ.comp (sec f), joint, iden, ?_, ?_⟩
  · exact fun f => (iden f _).trans (congrArg Y (recover f))
  filter_upwards [section_two joint, ready] with f hf h
  exact ⟨hf, h.mono fun g hh => rampReader_eq T u b m z q _ hh.1 hh.2⟩

end TetrominoDeposition.Cell
