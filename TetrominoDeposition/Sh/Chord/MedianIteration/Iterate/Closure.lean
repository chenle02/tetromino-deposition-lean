/-
Le Chen. P:sh-chord A4c. Median bound for every marked jar. Book, Chapters 14 and 20. Adapted
from Cell/StripIterationClosure.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Iterate.Transfer
public import TetrominoDeposition.Sh.Chord.MedianIteration.Division.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Link

/-- The median bound at every positive threshold in physical time. -/
theorem markStripIteration.{w} : MarkStripIteration.{w} :=
  markStripIterationOfDivision markStripDivision

end TetrominoDeposition.Sh.Link
