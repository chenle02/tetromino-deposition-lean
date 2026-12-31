/-
Le Chen. The fixed-count table for every IID experiment. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.FixedTable.Assembly
public import TetrominoDeposition.Ring.CountRange.Closure

@[expose] public section

namespace TetrominoDeposition.Ring

/-- The fixed-count table, conditional on the stated line and scale inputs. -/
theorem fixedTable.{u} : FixedTable.{u} := fixedTable_of CountRange.countRange

end TetrominoDeposition.Ring
