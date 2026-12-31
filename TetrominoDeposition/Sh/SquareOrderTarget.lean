/-
Le Chen. T:sh-order, SQ3 and SQ4 joined: P:sh-order from the estimates that its proof cites.
Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Sh.AnchorDurationsTarget
public import TetrominoDeposition.Sh.AnchorMixedTarget
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Sh.ColumnOrderTarget

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- **P:sh-order** from V1, V2 and V3 of P:sh-variance and from P:sh-mixed. The step at distance
one, which W10 needs, is the last clause of V1. -/
def SquareJoin : Prop :=
  AnchorSpatialMoments.{u} → AnchorInverseScale.{u} → AnchorDurations.{u} → AnchorMixed.{u} →
    SquareOrder.{u}

end TetrominoDeposition.Sh
