/-
Le Chen. T:sh-order, I16. The variance order of the upright bar from the estimates that
the proof cites, E:sh-bar-order-I16 of P:sh-bar-order. Book, Chapter 20, proof. Statement
only.
-/
module

public import TetrominoDeposition.TwoPieces.ShBridgeTarget
public import TetrominoDeposition.Sh.UprightInverseTarget
public import TetrominoDeposition.Sh.UprightMixedTarget

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- **I16**, for the bar's flat column in cells at every real age from some age on. The inputs are
the law of I3 at tilt zero, the moments of I8, the inverse scale of I9 and the mixed moment I15. -/
def UprightOrder : Prop :=
  Upright.Tilts.NearZero.{u} → Upright.FlatMoments.{u} → Upright.Spatial.ProfileMoments.{u} →
    UprightInverse.{u} → UprightMixed.{u} → TwoPieces.FlowOrder.{u} TwoPieces.barMark

end TetrominoDeposition.Sh
