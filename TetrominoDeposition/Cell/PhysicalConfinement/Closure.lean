/-
Le Chen. The two moving-strip conclusions. Book, Chapter 16 (E:tt-strip,
E:tt-strip-cost).
-/
module

public import TetrominoDeposition.Cell.PhysicalConfinement.Selection
public import TetrominoDeposition.Cell.PhysicalConfinement.Reader
public import TetrominoDeposition.Cell.PhysicalConfinement.Copies
public import TetrominoDeposition.Cell.PhysicalConfinement.Drift

@[expose] public section

namespace TetrominoDeposition.Cell

open PhysicalConfinement

/-- The two tests at one late age under failure of strict drop. -/
theorem physicalConfinement.{u} : PhysicalConfinement.{u} :=
  confinement

/-- The cost estimate at every sufficiently large age. -/
theorem physicalStripCost.{u} : PhysicalStripCost.{u} :=
  stripCost_of (stripCopies stripReader)

end TetrominoDeposition.Cell
