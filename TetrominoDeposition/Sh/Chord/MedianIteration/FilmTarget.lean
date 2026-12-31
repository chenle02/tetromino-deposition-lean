/-
Le Chen. P:sh-chord A4. Full half-line records for marked jars. Book, Chapters 14 and 20.
-/
module

public import TetrominoDeposition.Cell.SplitCopies

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set

namespace TetrominoDeposition.Sh.Link.Marked

open Graphical Cell

/-- The count path conditions are carried by the sample space, since
the coordinate σ-algebra alone cannot test all times simultaneously.
The law on this space specifies the distribution of the marks. -/
def filmSpace : Set Catalogue :=
  {f | ∀ i, f.1 i 0 = 0 ∧ Monotone (f.1 i) ∧ IsCadlag (f.1 i)}

abbrev Film := ↥filmSpace

def frames (f : Film) : Counts := f.val.1

def flags (f : Film) : Marks := f.val.2

abbrev tape (f : Film) := f.val

end TetrominoDeposition.Sh.Link.Marked
