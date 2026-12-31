/-
Le Chen. T:sh-order, final application to the two flat solutions. The conclusion is verbatim.
-/
module

public import TetrominoDeposition.TwoPieces.ShOrderTarget
public import TetrominoDeposition.Sh.AnchorChordApplicationTarget
public import TetrominoDeposition.Sh.AnchorEstimatesFromScalesTarget
public import TetrominoDeposition.Sh.AnchorCutMassFromScalesTarget
public import TetrominoDeposition.Sh.UprightJoinTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.TwoPieces

open Sh

universe u

/-- Chord endpoint, square secants, the three square applications,
bar reconstruction and matching, and the join at the I15 parameters. -/
def ShOrderFromApplications : Prop :=
  ChordExtreme.{u} → AnchorSecants.{u} →
  AnchorChordApplication.{u} → AnchorEstimatesFromScales.{u} → AnchorCutMassFromScales.{u} →
  UprightReconstruct.{u} → UprightMatched.{u} → UprightDeterminant.{u} →
  ShOrder.{u}

end TetrominoDeposition.TwoPieces
