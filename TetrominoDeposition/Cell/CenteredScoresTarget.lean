/-
Le Chen. Physical scores at zero tilt about the linear speed. Book, Chapters 14 and 15.
-/
module

public import TetrominoDeposition.Cell.FixedTestsTarget

@[expose] public section

namespace TetrominoDeposition.Cell

universe u

/-- The score input to both fixed tests steps, with a constant chosen
at fixed positive fraction before the clock space and physical age. -/
def CenteredScoresSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → CenteredScores.{u} α

end TetrominoDeposition.Cell
