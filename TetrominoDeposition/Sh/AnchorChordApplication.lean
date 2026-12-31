/-
Le Chen. T:sh-order, S1. Assemble the square spatial moments and inverse scale from the chord
variance test and square secants.
-/
module

public import TetrominoDeposition.Sh.AnchorChordApplicationTarget
import TetrominoDeposition.LineVariance.Closure
import TetrominoDeposition.Sh.PathProof
import TetrominoDeposition.Sh.Anchor.Closure
import TetrominoDeposition.Sh.AnchorProof
import TetrominoDeposition.Sh.Speed.Assembly
import TetrominoDeposition.Sh.AnchorGrown
import TetrominoDeposition.Sh.Equilibrium.Join
import TetrominoDeposition.Sh.Strict.Closure
import TetrominoDeposition.Sh.Scales.FlatPathTest
import TetrominoDeposition.Sh.Tests.UpperProof
import TetrominoDeposition.Sh.AnchorRedrawClosure
import TetrominoDeposition.Sh.AnchorContactsClosure
import TetrominoDeposition.Sh.MoveWords
import TetrominoDeposition.Sh.MoveGain
import TetrominoDeposition.Sh.MoveHinge
import TetrominoDeposition.Sh.AnchorLowerClosure
import TetrominoDeposition.Sh.Spatial.CountAssembly
import TetrominoDeposition.Sh.Spatial.PairClosure
import TetrominoDeposition.Sh.Spatial.VacancyFromPaths
import TetrominoDeposition.Sh.Spatial.GainsClosure
import TetrominoDeposition.Sh.AnchorInverseProof

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

/-- V1 and V2 for the square. Both use the same growth and strictness
estimates, and V2 takes the full V1 conclusion. -/
public theorem anchorChordApplication.{u} : AnchorChordApplication.{u} := by
  intro chord secants
  have growth := anchorGrown Speed.comparison.{u}
  have strict := Strict.anchorStrict chord (LineVariance.heightVarianceOnLine.{u}).2.2.2
    (anchorSpeedRays growth)
  have tests := anchorTests anchorLayer growth strict secants
  have redraw := anchorRedrawSupply tests.1
  have contacts := anchorContacts_of redraw tests secants
  have lower := anchorLower_of moveDuality moveGain (anchorHinge_of_layer anchorLayer)
    contacts tests.1 redraw
  have moments := AnchorMoment.fromParts AnchorMoment.countFromTests AnchorMoment.pairFromCount
    AnchorMoment.vacancyFromPaths AnchorMoment.gainsFromPair
    ⟨pathLayer, anchorPaths, anchorLayer, growth, strict, tests, contacts, lower⟩
  have inputs : Scales.Inputs.{u} := ⟨anchorLayer, growth, anchorEquilibrium growth, strict⟩
  exact ⟨moments, anchorInverseScale_of inputs Scales.flatPathTest moments⟩

end TetrominoDeposition.Sh
