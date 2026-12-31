/-
Le Chen. All inputs for the fixed-fraction conditional path test. Book, Chapter 14. Supplies
AgeTarget.lean.
-/
module

public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages

universe v

/-- The test inputs hold throughout the permitted band at each positive fraction. -/
def TestSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ a ∈ Ioc (0 : ℝ) (1/4), TestInput.{v} α a

end TetrominoDeposition.Ages
