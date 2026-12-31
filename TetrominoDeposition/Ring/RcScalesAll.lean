/-
Le Chen. The ring estimates in terms of the line scales in every universe.
-/
module

public import TetrominoDeposition.Ring.RcScalesClosure
public import TetrominoDeposition.Ring.RcScalesTransfer

@[expose] public section

namespace TetrominoDeposition.Ring

/-- The ring estimates hold for sample spaces in any universe. -/
theorem rcScales.{u} : RcScales.{u} :=
  RcScales.changeUniverse rcScalesZero

end TetrominoDeposition.Ring
