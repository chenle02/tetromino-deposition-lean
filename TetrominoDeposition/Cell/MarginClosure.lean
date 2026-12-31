/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.RateCrossing
public import TetrominoDeposition.Cell.CellTiltClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

universe v

theorem chordMargin : ChordMargin.{v} := by
  intro α hα Ω _ P _ N M h v z ω B hz hω hw ht hzB hB
  exact rate_crossing (cell_convex h) (minimum_zero h) (velocity_abs h hα)
    hα hz hω hw ht hzB hB

end TetrominoDeposition.Cell
