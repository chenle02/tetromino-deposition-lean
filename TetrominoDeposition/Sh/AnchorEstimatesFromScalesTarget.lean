/-
Le Chen. T:sh-order census S2. Square inputs for the cut mass,
two-copy shells and matching, from Q9 and Q10. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Sh.AnchorSlabCostsTarget
public import TetrominoDeposition.Sh.CutMass.InputsTarget
public import TetrominoDeposition.Sh.AnchorCrossingsTarget
public import TetrominoDeposition.Sh.SquareMatchTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- Supply arguments 04, 05, 07 and 08 of `TwoPieces.shOrder_of` from arguments
01 and 02, with one clock universe throughout. -/
def AnchorEstimatesFromScales : Prop :=
  AnchorSpatialMoments.{u} → AnchorInverseScale.{u} →
    AnchorSlabCosts.{u} ∧ Cuts.Parts.Supply.LocalAddition.{u} ∧
      AnchorCrossings.{u} ∧ SquareMatch.DiameterRates.{u}

end TetrominoDeposition.Sh
