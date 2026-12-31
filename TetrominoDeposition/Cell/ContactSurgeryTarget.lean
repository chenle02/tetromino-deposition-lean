/-
Le Chen. Second part. The recursion from the change of the clocks in one slab. Book,
Chapter 15. Statement only.
-/
module

public import TetrominoDeposition.Cell.ContactRecursionTarget
public import TetrominoDeposition.Cell.SlabTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe u

/-- The last time read from the changed clocks. The slab lemma gives the choice
of lengths, the slab that can be changed and the list of tests; the redraw
gives the cost of a failed test. The wait for an E launch beside the cut
and the last age are left to the proof. -/
def RecursionFromSurgery : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) → SlabWinner.{u} α → RedrawCost.{u} α →
    ContactRecursion.{u} α

end TetrominoDeposition.Cell
