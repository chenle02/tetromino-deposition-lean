/-
Le Chen. The comparison of ages at a prescribed cell of slopes, for every positive fraction.
Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SpeedInputTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages

universe v

/-- A03 as A04 uses it: the premise CellAges of SpeedInputSupply, at every positive fraction and
with no other hypothesis. -/
def CellAgesSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → CellAges.{v} α

end TetrominoDeposition.Ages
