/-
Le Chen. Two reserved events in a specified gap of a sublist. Book, Chapter 13. For the competition
argument, Chapter 13 credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.SpacingMassClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

universe v

theorem windowSpacing : WindowSpacing.{v} := ⟨windowWords.{v},spacingMass.{v}⟩

end TetrominoDeposition.Cell
