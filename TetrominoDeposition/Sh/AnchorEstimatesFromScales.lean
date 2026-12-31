/- Le Chen. Square estimates from Q9 and Q10, census S2. -/
module

public import TetrominoDeposition.Sh.AnchorEstimatesFromScalesTarget
import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III1.Closure
import TetrominoDeposition.Sh.AnchorCrossings.Slabs.TiltBound
import TetrominoDeposition.Sh.AnchorCrossings.Slabs.UpperBins
import TetrominoDeposition.Sh.AnchorCrossings.Slabs.Costs
import TetrominoDeposition.Sh.AnchorCrossings.Slabs.Closure
import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Repetition
import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.ShortfallFromMoments
import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Return
import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Unit
import TetrominoDeposition.Sh.AnchorCrossings.Confined.Closure
import TetrominoDeposition.Sh.AnchorCrossings.Dual.Closure
import TetrominoDeposition.Sh.AnchorCrossings.Condition.Closure
import TetrominoDeposition.Sh.AnchorCrossings.FromInputs
import TetrominoDeposition.Sh.CutMass.Addition.FreeTimes
import TetrominoDeposition.Sh.CutMass.Addition.FromInputs
import TetrominoDeposition.Sh.CutMass.FreeMotionFromCosts
import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.GainFromUnit
import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.RatesFromInputs

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- The same short connection and bin estimates give both forms of slab control.
One unit gain supplies the confined return and the amplified diameter input. -/
theorem anchorEstimatesFromScales : AnchorEstimatesFromScales.{u} := by
  intro moments inv
  have short := (Crossing.Slab.fromDirections inv).2
  have tilt := Crossing.Slab.tiltBound inv short
  have upper := Crossing.Slab.upperBins inv short
  have costs := anchorSlabCosts short tilt upper
  have slabs := Crossing.slabs short tilt upper
  have shortfall := Crossing.Confined.shortfallFromMoments moments inv
  have repeatCost := Crossing.Confined.repeatFromCosts costs
  have ret := Crossing.Confined.returnFromInputs costs inv repeatCost shortfall
  have gain := Crossing.Confined.fromReturn costs ret
  have confined := Crossing.confinedReturn gain
  have times := Cuts.Parts.Supply.Addition.freeTimesFromScale inv
  have addition := Cuts.Parts.Supply.Addition.fromInputs confined times
  have crossings := Crossing.fromInputs Crossing.dualBounds slabs confined Crossing.condition
  have motion := Cuts.Parts.Supply.freeMotionFromCosts costs
  have rates := Ramp.freeRates inv (Ramp.gainFromUnit gain) costs motion
  exact ⟨costs, addition, crossings, rates⟩

end TetrominoDeposition.Sh
