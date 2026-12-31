/-
Le Chen. P:sh-chord A3, Book, Chapter 20. Statement.
-/
module

public import TetrominoDeposition.Sh.MarkRanges.Closure
public import TetrominoDeposition.Sh.MarkReplace.Closure

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Link

/-- Range, replacement and translation estimates under the usable envelope. -/
theorem rangesForJar.{w} : RangesForJar.{w} :=
  ⟨markRanges, markReplace⟩

end TetrominoDeposition.Sh.Link
