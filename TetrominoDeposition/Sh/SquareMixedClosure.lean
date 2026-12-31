/- Le Chen. T:sh-order. Square mixed moment from matching, II and M1–M2. -/
module

public import TetrominoDeposition.Sh.AnchorLawsProof
public import TetrominoDeposition.Sh.AnchorMixedClosure
public import TetrominoDeposition.Sh.AnchorMixedTransferClosure
public import TetrominoDeposition.Sh.AnchorPhysicalScale
public import TetrominoDeposition.Sh.FlatComparison.Closure
public import TetrominoDeposition.Sh.RightSite.Proof
public import TetrominoDeposition.Sh.SquareExchangeClosure

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- Project the flat moments from V1 for B1. Use the same physical
scale supplier in the flat comparison and in the transfer to V2. -/
theorem anchorMixed_of_matching (v1 : AnchorSpatialMoments.{u}) (v2 : AnchorInverseScale.{u})
    (inputs : SquareMatch.Inputs.{u}) (matching : SquareMatch.FromInputs.{u}) :
    AnchorMixed.{u} := by
  have ii := PhysicalScale.fromVariance v1 v2
  have site : AnchorRightSite.{u} := by
    obtain ⟨_, _, C, _, _, _, _, hm, _⟩ := v1.1
    exact anchorRightSite inputs.laws ⟨C, hm⟩
  have flat := anchorFlatMixed ii Anchor.anchorLaws v1 site inputs.mass
    (anchorExchange_of_matching inputs matching)
  exact anchorMixed v2 ii flat (anchorMixedTransfer v1 v2)

/-- Apply X1b and expose the remaining square inputs separately. -/
theorem squareMixed_of (v1 : AnchorSpatialMoments.{u}) (v2 : AnchorInverseScale.{u})
    (mass : AnchorCutMass.{u}) (costs : AnchorSlabCosts.{u})
    (addition : Cuts.Parts.Supply.LocalAddition.{u}) (interior : AnchorInterior.{u})
    (crossings : AnchorCrossings.{u}) (rates : SquareMatch.DiameterRates.{u})
    (copies : TwoCopy.FromCosts.{u}) (clock : SquareMatch.ClockSpace)
    (radius : SquareMatch.OneRadius.{u}) (assemble : SquareMatch.Assembly.{u}) :
    AnchorMixed.{u} :=
  anchorMixed_of_matching v1 v2
    (squareMatchInputs anchorVacancyLaws mass costs addition interior crossings rates copies)
    (squareMatchFromParts clock radius assemble)

end TetrominoDeposition.Sh
