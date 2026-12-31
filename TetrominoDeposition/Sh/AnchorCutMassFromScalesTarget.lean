/-
Le Chen. T:sh-order, square S3. Apply the B2–B4 cut estimates. Book, Chapter 20. Statement
only.
-/
module

public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Sh.AnchorSlabCostsTarget
public import TetrominoDeposition.Sh.CutMass.InputsTarget
public import TetrominoDeposition.Sh.CutMassTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- Supply argument 03 of TwoPieces.shOrder_of from 01, 02, 04 and 05.
The conclusion includes all three cut estimates on the same scales. -/
def AnchorCutMassFromScales : Prop :=
  AnchorSpatialMoments.{u} → AnchorInverseScale.{u} →
    AnchorSlabCosts.{u} → Cuts.Parts.Supply.LocalAddition.{u} → AnchorCutMass.{u}

end TetrominoDeposition.Sh
