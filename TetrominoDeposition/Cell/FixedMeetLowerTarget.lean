/-
Le Chen. The common-start bound from disjoint launch certificates. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedTestsSecondTarget

@[expose] public section

namespace TetrominoDeposition.Cell

universe u

/-- The meeting input to FixedTestsSecond at every fraction, including
zero and one, in every universe of the marked clock space. -/
def FixedMeetLowerSupply : Prop :=
  ∀ α : unitInterval, FixedMeetLower.{u} α

end TetrominoDeposition.Cell
