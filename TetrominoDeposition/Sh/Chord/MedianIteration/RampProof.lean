/-
Le Chen. P:sh-chord A4a for marked jars. Book, Chapters 14 and 20. Only the median comparison
takes the A3 replacement estimate.
-/
module

public import TetrominoDeposition.Sh.Chord.MedianIteration.Counting.Parent
public import TetrominoDeposition.Sh.Chord.MedianIteration.Median.Closure
public import TetrominoDeposition.Sh.RangesProof

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Link

/-- From replacement and translation of the physical score to one common
ramp, the variance decomposition and the averaged single-child bound. -/
theorem markRampsOfReplace.{w} (rep : MarkReplace.{w}) : MarkRamps.{w} :=
  ⟨markMedianRamps rep, markChildCount, markClipTranslations⟩

/-- A4a for every marked jar at the type, using A3 at the same universe. -/
theorem markRamps.{w} : MarkRamps.{w} := markRampsOfReplace markReplace

end TetrominoDeposition.Sh.Link
