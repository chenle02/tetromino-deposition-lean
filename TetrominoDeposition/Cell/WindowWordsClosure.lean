/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WindowLaw
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

universe v

open Competition

theorem windowWords : WindowWords.{v} := by
  intro d L _ s t T hst htT
  constructor
  · intro n hn B R
    exact ⟨split_segment hn B d L hst htT,window_histogram hn B d hst⟩
  intro α Ω _ P _ N B h R inst
  have hg := shifted_inputs h d
  obtain ⟨hk,hx,_,_⟩ := (lineWordLaw L).2 α Ω P _ _ hg
  exact ⟨takeWindow_meas hk hx.1 t T,takeWindow_meas hk hx.1 s t,
    takeWindow_meas hk hx.1 0 s,Competition.block_law L hg hst htT⟩

end TetrominoDeposition.Cell
