/-
Le Chen. The flat input of the age estimates at every positive fraction. Book, Chapter 14
(L:power-log at slope zero, C:power-log).
-/
module

public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section

namespace TetrominoDeposition.Ages

universe u

/-- At each fixed positive fraction the flat start has invariant local limits
on every diagram, and its fluctuation at zero slope grows at least like
t^(1/4) up to logarithms, with constants common to all diagrams. -/
def FlatInputs : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → FlatInput.{u} α

end TetrominoDeposition.Ages
