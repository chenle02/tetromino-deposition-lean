/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.TiltFloor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem cellReach : CellReach.{v} := by
  constructor
  · intro n hn b s t hst x y
    exact reach_interval hn hst
  intro α ha Ω _ P _ N B h
  exact ⟨fun _ _ hst y d => ⟨outward_law h hst y d,outward_average h hst y d⟩,
    sharp_tilt h,tilt_floor h ha⟩

end TetrominoDeposition.Cell
