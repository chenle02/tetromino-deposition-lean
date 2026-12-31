/-
Le Chen. The common speed on the line, its mean formula and its response to tilt. Book,
Chapter 4.
-/
module

public import TetrominoDeposition.Cell.SpeedOrder

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- A common speed on the integer line for every interacting mark law.
Use either fixed end for the limit and the supremum of normalized means. -/
theorem commonVelocity.{u} : CommonVelocity.{u} := by
  intro μ _ hμ S _ P _ N B h
  refine ⟨speed_common h hμ .input,?_,speed_convex h .output,
    speed_tilt h .output,speed_bounds h .output⟩
  intro side u z
  rw [← speed_common h hμ side]
  exact ⟨ratio_lub h side u z,meanRatio_limit h side u z⟩

end TetrominoDeposition.Cell
