/- Le Chen. T:sh-order, S3. The cut mass estimate uses the same motion bound for early cuts,
gradients and free diameter. -/
module

public import TetrominoDeposition.Sh.AnchorCutMassFromScalesTarget
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Repetition
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Return
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.ShortfallFromMoments
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Unit
public import TetrominoDeposition.Sh.AnchorDurationsClosure
public import TetrominoDeposition.Sh.AnchorShape
public import TetrominoDeposition.Sh.CommonShellsProof
public import TetrominoDeposition.Sh.CutMass.Closure
public import TetrominoDeposition.Sh.CutMass.CountsFromTests
public import TetrominoDeposition.Sh.CutMass.CoverFromShells
public import TetrominoDeposition.Sh.CutMass.Crude
public import TetrominoDeposition.Sh.CutMass.Early.Reach
public import TetrominoDeposition.Sh.CutMass.Early.Reader
public import TetrominoDeposition.Sh.CutMass.EarlyFromMotion
public import TetrominoDeposition.Sh.CutMass.FreeMotionFromCosts
public import TetrominoDeposition.Sh.CutMass.GradientsFromMotion
public import TetrominoDeposition.Sh.CutMass.Meetings.BinLossFromInputs
public import TetrominoDeposition.Sh.CutMass.Meetings.CostsFromSlab
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.FixedCutFromInputs
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.FreeDiameterFromCut
public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.GainFromUnit
public import TetrominoDeposition.Sh.CutMass.Meetings.Exposure.Closure
public import TetrominoDeposition.Sh.CutMass.Meetings.FromParts
public import TetrominoDeposition.Sh.CutMass.OriginShellsFromCommon
public import TetrominoDeposition.Sh.CutMass.Packed.Closure
public import TetrominoDeposition.Sh.CutMass.RoutingFromSite
public import TetrominoDeposition.Sh.CutMass.Site.Closure
public import TetrominoDeposition.Sh.RightSite.Proof
public import TetrominoDeposition.Sh.Vacancy.Closure
public import TetrominoDeposition.Sh.VacancyBounds.Closure
public import TetrominoDeposition.Sh.VacancyCapReaders
public import TetrominoDeposition.Sh.VacancyLaws.Closure

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open Cuts.Parts Cuts.Parts.Supply

universe u

/-- B2–B4 from the two square scale estimates, slab costs and local addition. -/
theorem anchorCutMassFromScales : AnchorCutMassFromScales.{u} := by
  intro moments inv slabs addition
  have right : AnchorRightSite.{u} := by
    obtain ⟨_, _, C, _, _, _, _, flat, _⟩ := moments.1
    exact anchorRightSite anchorVacancyLaws ⟨C, flat⟩
  have bounds := anchorVacancyBounds anchorVacancy
  have motion := freeMotionFromCosts slabs
  have cover := coverFromShells (originShellsFromCommon (commonShells slabs))
  have tested := countsFromTests (testsFromAddition addition)
  -- Derive the fixed cut from the return estimate, before using any routing.
  have shortfall := Crossing.Confined.shortfallFromMoments moments inv
  have ret := Crossing.Confined.returnFromInputs slabs inv
    (Crossing.Confined.repeatFromCosts slabs) shortfall
  have gain := Crossing.Confined.fromReturn slabs ret
  have fixed := Ramp.fixedCut inv (Ramp.gainFromUnit gain)
  have duration := anchorDurations_of anchorSpeeds moments inv
  have meetings := Meetings.fromParts (Meetings.freeDiameterFromCut fixed slabs motion)
    (Meetings.costsFromSlab slabs motion) (Meetings.binLossFromInputs moments inv duration)
    Meetings.panelExposure
  have routing := routingFromSite (siteFromMeetings moments meetings)
  exact Cuts.Parts.fromInputs right bounds Vacancy.capReaders pairReader reach
    (crude right bounds) (earlyFromMotion motion) cover tested (gradientsFromMotion motion) routing

end TetrominoDeposition.Sh
