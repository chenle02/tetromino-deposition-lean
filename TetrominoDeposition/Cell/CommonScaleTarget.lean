/-
Le Chen. One velocity and one inverse scale for all clock spaces. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleTarget

@[expose] public section

namespace TetrominoDeposition.Cell

universe u

/-- At each fixed positive fraction there are a velocity v, the same on every
marked clock space, with strict gain at every positive slope, and an inverse
scale B of that v with its elementary properties. Both precede the space. -/
def CommonScale : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∃ v B : ℝ → ℝ, CommonVelocityOn.{u} α v ∧ StrictSpeedGain v ∧ PhysicalScaleProps v B

end TetrominoDeposition.Cell
