/-
Le Chen. Summing the gains over a deterministic time grid. Book, Chapters 13 and 14. For the
comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.GridGainClosure
public import TetrominoDeposition.Cell.GridControlClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

universe v

theorem gridComparison : GridComparison.{v} := ⟨gridGain,gridControl⟩

end TetrominoDeposition.Cell
