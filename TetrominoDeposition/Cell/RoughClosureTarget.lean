/-
Le Chen. Statement. The rough-contact supply from the local cover.
-/
module

public import TetrominoDeposition.Cell.IncrementSupplyTarget
public import TetrominoDeposition.Cell.LocalCoverTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe u

/-- The local cover is the only input of `RoughContacts`. -/
def RoughFromCover : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → LocalCover.{u} α → RoughContacts.{u} α

end TetrominoDeposition.Cell
