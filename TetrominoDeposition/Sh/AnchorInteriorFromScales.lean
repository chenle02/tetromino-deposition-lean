/- Le Chen. The only square estimates supplied from SQ1 are V1 and V2.
The two uses of IV.1 share one unit-gain proof. -/
module

public import TetrominoDeposition.Sh.AnchorInteriorClosure
public import TetrominoDeposition.Sh.AnchorShape
public import TetrominoDeposition.Sh.AnchorDurationsClosure
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Closure
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.TiltBound
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.UpperBins
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Repetition
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.ShortfallFromMoments
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Return
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Unit
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Closure
public import TetrominoDeposition.Sh.CutMass.Addition.FreeTimes
public import TetrominoDeposition.Sh.CutMass.Addition.FromInputs
public import TetrominoDeposition.Sh.CutMass.Meetings.BinLossFromInputs
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.GainFromUnit
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.FixedCutFromInputs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- Assemble V.3 on Q9 and Q10, without an additional refill or matching input. -/
theorem anchorInteriorFromScales (moments : AnchorSpatialMoments.{u})
    (inv : AnchorInverseScale.{u}) : AnchorInterior.{u} := by
  have short := (Crossing.Slab.fromDirections inv).2
  have tilt := Crossing.Slab.tiltBound inv short
  have upper := Crossing.Slab.upperBins inv short
  have slabs := anchorSlabCosts short tilt upper
  have shortfall := Crossing.Confined.shortfallFromMoments moments inv
  have repeatCost := Crossing.Confined.repeatFromCosts slabs
  have ret := Crossing.Confined.returnFromInputs slabs inv repeatCost shortfall
  have gain := Crossing.Confined.fromReturn slabs ret
  have free := Cuts.Parts.Supply.Addition.freeTimesFromScale inv
  have addition := Cuts.Parts.Supply.Addition.fromInputs (Crossing.confinedReturn gain) free
  have durations := anchorDurations_of anchorSpeeds moments inv
  have loss := Cuts.Parts.Supply.Meetings.binLossFromInputs moments inv durations
  have fixed := Ramp.fixedCut inv (Ramp.gainFromUnit gain)
  exact anchorInterior addition short tilt upper loss fixed inv

end TetrominoDeposition.Sh
