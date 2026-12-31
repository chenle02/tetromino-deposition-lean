/-
Le Chen. T:sh-order. The variance of the square's anchor at zero has order
t^(2/3) at every real age from some age on. Book, Chapter 20, with the parts 1 and 2 of the
proof of P:sh-order. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorSquaresTarget
public import TetrominoDeposition.Sh.ColumnOrderTarget

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- Unit W9. The inputs are the moments V1, the inverse scale V2 and the durations V3 of
P:sh-variance, and P:sh-mixed. -/
def RealAges : Prop :=
  AnchorSpatialMoments.{u} → AnchorInverseScale.{u} → AnchorDurations.{u} → AnchorMixed.{u} →
    AnchorOrder.{u}

end TetrominoDeposition.Sh
