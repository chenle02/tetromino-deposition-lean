/- Le Chen. T:sh-order, variance orders for the square and the upright bar. -/
module

public import TetrominoDeposition.TwoPieces.ShOrderTarget
import TetrominoDeposition.TwoPieces.ShOrderFinal
import TetrominoDeposition.LineVariance.Closure
import TetrominoDeposition.Sh.ChordEdge.FullMomentProof
import TetrominoDeposition.Sh.AnchorProof
import TetrominoDeposition.Sh.Speed.Assembly
import TetrominoDeposition.Sh.AnchorGrown
import TetrominoDeposition.Sh.Equilibrium.Join
import TetrominoDeposition.Sh.Strict.Closure
import TetrominoDeposition.Sh.Scales.FromParts
import TetrominoDeposition.Sh.Scales.EnvelopeAndRatios
import TetrominoDeposition.Sh.Scales.FlatPathTest
import TetrominoDeposition.Sh.Scales.ChoicesAndSteering
import TetrominoDeposition.Sh.Scales.Multiplier
import TetrominoDeposition.Sh.Scales.StationaryComparison
import TetrominoDeposition.Sh.Scales.EntirePath
import TetrominoDeposition.Sh.Decay.FromParts
import TetrominoDeposition.Sh.Decay.Mad
import TetrominoDeposition.Sh.Decay.Runs.Closure
import TetrominoDeposition.Sh.Decay.NoRow
import TetrominoDeposition.Sh.Decay.PathTail
import TetrominoDeposition.Sh.Decay.BoundsProof
import TetrominoDeposition.Sh.Secants.Assembly
import TetrominoDeposition.Sh.AnchorChordApplication
import TetrominoDeposition.Sh.AnchorEstimatesFromScales
import TetrominoDeposition.Sh.AnchorCutMassFromScales
import TetrominoDeposition.Sh.UprightMatch.Reconstruction
import TetrominoDeposition.Sh.UprightMatchedProof
import TetrominoDeposition.Sh.UprightJoinProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.TwoPieces

open Sh

/-- T:sh-order for both flat solutions, at every universe. -/
public theorem shOrder.{u} : ShOrder.{u} := by
  have growth := anchorGrown Speed.comparison.{u}
  have equilibrium := anchorEquilibrium growth
  have strict := Strict.anchorStrict (chordVarianceTest chordStrict chordExtreme)
    (LineVariance.heightVarianceOnLine.{u}).2.2.2 (anchorSpeedRays growth)
  have scales := Scales.fromParts Scales.envelopeAndRatios Scales.flatPathTest
    Scales.choicesAndSteering Scales.multiplier Scales.stationaryComparison Scales.entirePath
    anchorLayer growth equilibrium strict
  have decay := Decay.from_parts Decay.hits Decay.runs Decay.noRow
    growth equilibrium strict scales Decay.pathTail (Decay.deviationFromInputs growth strict)
  have secants := Secants.anchor_secants growth strict scales decay
  exact shOrderFromApplications chordExtreme secants anchorChordApplication
    anchorEstimatesFromScales anchorCutMassFromScales Upright.MatchPort.uprightReconstruct
    uprightMatched uprightDeterminant

end TetrominoDeposition.TwoPieces
