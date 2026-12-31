/-
Le Chen. T:sh-order, application S1 of the square proof census. U3 of P:sh-chord and S3 of
P:sh-scales to V1 and V2 of P:sh-variance. Statement only.
-/
module

public import TetrominoDeposition.Sh.ChordTarget
public import TetrominoDeposition.Sh.AnchorSecantsTarget
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

/-- S1 supplies the first two arguments of `TwoPieces.shOrder_of` at one universe.
The square secant estimate (Q5) remains an explicit premise. -/
def AnchorChordApplication.{u} : Prop :=
  ChordVarianceTest.{u} → AnchorSecants.{u} →
    AnchorSpatialMoments.{u} ∧ AnchorInverseScale.{u}

end TetrominoDeposition.Sh
