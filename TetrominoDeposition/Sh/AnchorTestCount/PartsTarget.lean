/- Le Chen. A4 for refills. Book, Chapter 20. Statement only. -/
module

public import TetrominoDeposition.Sh.AnchorCountTarget
public import TetrominoDeposition.Sh.CutMass.InputsTarget

@[expose] public section

namespace TetrominoDeposition.Sh.AnchorTestCount

/-- A3 supplies the weighted count for the actual refill boxes.
The resampling assertion uses the original clock law. -/
def FromAddition.{u} : Prop :=
  Cuts.Parts.Supply.LocalAddition.{u} → AnchorCount.{u}

end TetrominoDeposition.Sh.AnchorTestCount
