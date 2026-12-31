/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.SharedInputClosure
public import TetrominoDeposition.Cell.InterleavedTurnClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

universe v

theorem changeDetection : ChangeDetection.{v} :=
  ⟨commonTurn,interleavedTurn,sharedInput.{v}⟩

end TetrominoDeposition.Cell
