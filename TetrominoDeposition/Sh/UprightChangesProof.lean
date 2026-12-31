/-
Le Chen. T:sh-order, I14 W1. The eight changes and the lines of one original, for the
bar. Book, Chapter 20, E:sh-match-2 and the eight changes after it.
-/
module

public import TetrominoDeposition.Sh.UprightChangesProofEight
public import TetrominoDeposition.Sh.UprightChangesProofLines

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh

universe u

/-- W1. The unit conversion of the prices is not needed for the lines. -/
theorem uprightChanges : UprightChanges.{u} where
  changes := fun _ _ hS _ _ hP => Upright.Matching.eightChanges hS hP
  lines := fun paths _ _ g hS _ => Upright.Matching.Paired.lineData paths hS (g 0)

end TetrominoDeposition.Sh
