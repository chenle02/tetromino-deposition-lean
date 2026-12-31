/- Le Chen. Square V.3 for T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorCount
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.Costs
public import TetrominoDeposition.Sh.AnchorBandWeightsClosure
public import TetrominoDeposition.Sh.AnchorPairLayersClosure
public import TetrominoDeposition.Sh.AnchorCylinder.MidClosure
public import TetrominoDeposition.Sh.AnchorClose.Closure
public import TetrominoDeposition.Sh.AnchorCylinder.Inside

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- The same slab and pair estimates control both the independent
midpoints and the two pieces of the interior test. -/
theorem anchorInterior
    (addition : Cuts.Parts.Supply.LocalAddition.{u})
    (short : Crossing.Slab.ShortJoin.{u})
    (tilt : Crossing.Slab.TiltBound.{u})
    (upper : Crossing.Slab.UpperBins.{u})
    (loss : Cuts.Parts.Supply.Meetings.BinLoss.{u})
    (fixed : Ramp.FixedCut.{u})
    (inv : AnchorInverseScale.{u}) : AnchorInterior.{u} := by
  have count := anchorCount addition
  have slabs := anchorSlabCosts short tilt upper
  have bands := anchorBandWeights_of loss
  have pairs := anchorPairLayers_of slabs fixed
  have midpoint := anchorMidpoint_of slabs bands pairs
  have close := anchorCloseFromInputs inv midpoint
  exact anchorInterior_of count slabs pairs close

end TetrominoDeposition.Sh
