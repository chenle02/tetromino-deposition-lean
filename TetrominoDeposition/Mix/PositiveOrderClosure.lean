/-
Le Chen. Milestones 2 and 3 of plan (c), the closure: T:mix-order at every fraction 0 < α ≤ 1
from the theorems of the units. Each named input of a unit is the conclusion of an earlier
step, so a missing or a different input does not compile. Book, Chapter 19.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentitiesParam.Closure
public import TetrominoDeposition.Mix.LocalMotion.Motion
public import TetrominoDeposition.Mix.SlopeRange.RangeBridge
public import TetrominoDeposition.Mix.SlopeRange.SlopeEngine
public import TetrominoDeposition.Mix.FastPathRate.Scale
public import TetrominoDeposition.Mix.AgesInputs
public import TetrominoDeposition.Mix.Bins.Closure
public import TetrominoDeposition.Mix.ComparisonDirections
public import TetrominoDeposition.Mix.ComparisonGradient
public import TetrominoDeposition.Mix.ComparisonStart
public import TetrominoDeposition.Mix.Contenders.Diameter
public import TetrominoDeposition.Mix.Contenders.FixedRadius
public import TetrominoDeposition.Mix.Contenders.Loss
public import TetrominoDeposition.Mix.Contenders.Panels
public import TetrominoDeposition.Mix.Costs.Closure
public import TetrominoDeposition.Mix.CountAbsorb
public import TetrominoDeposition.Mix.CountWinners
public import TetrominoDeposition.Mix.CutGradientsJoin
public import TetrominoDeposition.Mix.CutMatchProof
public import TetrominoDeposition.Mix.CutMeetings
public import TetrominoDeposition.Mix.CutOptions
public import TetrominoDeposition.Mix.CutRadii
public import TetrominoDeposition.Mix.CutRejoin
public import TetrominoDeposition.Mix.CutWitness.Paths
public import TetrominoDeposition.Mix.DeterminantSupplyClosure
public import TetrominoDeposition.Mix.DeviationClosure
public import TetrominoDeposition.Mix.Displace.Closure
public import TetrominoDeposition.Mix.Double.Closure
public import TetrominoDeposition.Mix.DropClose
public import TetrominoDeposition.Mix.DyadicClosure
public import TetrominoDeposition.Mix.ExcessClose
public import TetrominoDeposition.Mix.FailedAssembly
public import TetrominoDeposition.Mix.FailedTestsProof
public import TetrominoDeposition.Mix.FreeScores.Assemble
public import TetrominoDeposition.Mix.FreeScores.Halves
public import TetrominoDeposition.Mix.GainProof
public import TetrominoDeposition.Mix.GoodChangeEvery
public import TetrominoDeposition.Mix.GridCostSupply
public import TetrominoDeposition.Mix.Interior.Bands
public import TetrominoDeposition.Mix.Interior.Close
public import TetrominoDeposition.Mix.Interior.Cover
public import TetrominoDeposition.Mix.Interior.Gap
public import TetrominoDeposition.Mix.Interior.Inside
public import TetrominoDeposition.Mix.Joins.AllPairs
public import TetrominoDeposition.Mix.Joins.FarJoins
public import TetrominoDeposition.Mix.KSecantClosure
public import TetrominoDeposition.Mix.LateCalm
public import TetrominoDeposition.Mix.LevelTestsProof
public import TetrominoDeposition.Mix.LossProof
public import TetrominoDeposition.Mix.LowerScoresProof
public import TetrominoDeposition.Mix.MaximaClosure
public import TetrominoDeposition.Mix.Meet.Common
public import TetrominoDeposition.Mix.Meet.Supply
public import TetrominoDeposition.Mix.MeetingCount
public import TetrominoDeposition.Mix.MixedClosure
public import TetrominoDeposition.Mix.NearCuts.CountMoments
public import TetrominoDeposition.Mix.NearCuts.Late
public import TetrominoDeposition.Mix.NearCuts.Means
public import TetrominoDeposition.Mix.NearCuts.Total
public import TetrominoDeposition.Mix.Order.Closure
public import TetrominoDeposition.Mix.Ordinary.Closure
public import TetrominoDeposition.Mix.PathCost.Dual
public import TetrominoDeposition.Mix.PathCost.Lines
public import TetrominoDeposition.Mix.PathCost.Lower
public import TetrominoDeposition.Mix.PathCost.Pieces
public import TetrominoDeposition.Mix.PathCost.Tilted
public import TetrominoDeposition.Mix.PathMoments
public import TetrominoDeposition.Mix.PathMotion
public import TetrominoDeposition.Mix.PriceClosure
public import TetrominoDeposition.Mix.ProfileLower
public import TetrominoDeposition.Mix.ProfileUpper
public import TetrominoDeposition.Mix.RadiiSupplyClosure
public import TetrominoDeposition.Mix.RadiusProof
public import TetrominoDeposition.Mix.RegainProof
public import TetrominoDeposition.Mix.RepeatSupply
public import TetrominoDeposition.Mix.Respond.Closure
public import TetrominoDeposition.Mix.Restrict.Closure
public import TetrominoDeposition.Mix.ReturnEvery
public import TetrominoDeposition.Mix.SavingIterate
public import TetrominoDeposition.Mix.ScaleClosure
public import TetrominoDeposition.Mix.ScaleRatioProof
public import TetrominoDeposition.Mix.SharedLaunch.Proof
public import TetrominoDeposition.Mix.Shell.Holds
public import TetrominoDeposition.Mix.Shell.Nesting
public import TetrominoDeposition.Mix.ShellCount
public import TetrominoDeposition.Mix.ShellTestsProof
public import TetrominoDeposition.Mix.ShortfallProof
public import TetrominoDeposition.Mix.SingleJoin
public import TetrominoDeposition.Mix.SingleVarianceProof
public import TetrominoDeposition.Mix.SiteCountClosure
public import TetrominoDeposition.Mix.SlabTestsProof
public import TetrominoDeposition.Mix.SpaceMomentsClosure
public import TetrominoDeposition.Mix.StripLinesProof
public import TetrominoDeposition.Mix.SurgeryClosure
public import TetrominoDeposition.Mix.TiltedBound
public import TetrominoDeposition.Mix.TiltedMeanSupply
public import TetrominoDeposition.Mix.TiltedVarianceSupply
public import TetrominoDeposition.Mix.TouchSurgery
public import TetrominoDeposition.Mix.WeightsSupplyClosure

public section

namespace TetrominoDeposition.Mix

universe v

/-- The theorem `f` with its inputs taken from the steps before, or one part of its conclusion. -/
local macro "from_step " f:term : tactic => `(tactic| first
  | exact $f | exact ($f).1 | exact ($f).2 | exact ($f).2.1 | exact ($f).2.2
  | exact ($f).2.2.1 | exact ($f).2.2.2)

/-- The units before D11, on every space: first the inputs of L:mix-a76 and of L:mix-exchange, then
what the later units use. -/
theorem before_determinant :
    UniformScale.{v} ∧ UniformPowerRatio.{v} ∧ UniformCutWeights.{v} ∧ UniformLateCuts.{v} ∧
    UniformOptions.{v} ∧ UniformCutMeetings.{v} ∧ UniformCutMatch.{v} ∧ UniformShellTests.{v} ∧
    UniformFlatOscillation.{v} ∧ UniformProfileUpper.{v} ∧ UniformDisplacement.{v} ∧
    UniformDirections.{v} ∧ UniformProfileGradient.{v} ∧ UniformProfileLower.{v} ∧
    UniformDeviation.{v} ∧ UniformScaleRatio.{v} ∧ UniformLoss.{v} := by
  have h_UniformCurvature : UniformCurvature.{v} := by from_step uniformCurvature
  have h_UniformModulus : UniformModulus.{v} := by from_step uniformModulus
  have h_UniformGap : UniformGap.{v} := by from_step (AgesAll.uniformGap_of_modulus ‹_› ‹_›)
  have h_KSecantInput : KSecantInput.{v} := by from_step (ksecant_of ‹_› ‹_›)
  have h_UniformSpatialSlopeOne : UniformSpatialSlopeOne.{v} := by
    from_step (SlopeRange.uniformSpatialSlopeOne_of_kSecantInput ‹_›)
  have h_UniformRange : UniformRange.{v} := by from_step (uniformRange_of_slopeOne ‹_›)
  have h_KSecantsAll : KSecantsAll.{v} := by from_step (ksecants_of ‹_› ‹_›)
  have h_UniformSpatialSlope : UniformSpatialSlope.{v} := by
    from_step (SlopeRange.uniformSpatialSlope_of_kSecantsAll ‹_›)
  have h_UniformMotionPlain : UniformMotionPlain.{v} := by from_step (motionPlain_of_gap ‹_›)
  have h_UniformStickyRate : UniformStickyRate.{v} := by from_step (FastPathRate.stickyRate_of_motion ‹_›)
  have h_UniformLowerScoresEvery : UniformLowerScoresEvery.{v} := by
    from_step (lowerScoresSupplyEvery ‹_›)
  have h_UniformReturnEvery : UniformReturnEvery.{v} := by
    from_step (uniformReturnSupplyEvery ‹_› ‹_›)
  have h_UniformGoodChange : UniformGoodChange.{v} := by from_step (goodChangeSupplyEvery ‹_› ‹_›)
  have h_UniformSpeedUpper : UniformSpeedUpper.{v} := by from_step uniformSpeedUpper
  have h_UniformMotionCover : UniformMotionCover.{v} := by
    from_step (LocalMotion.motionCover_of ‹_› ‹_›)
  have h_UniformSlabTests : UniformSlabTests.{v} := by from_step (slabTests_supply ‹_› ‹_›)
  have h_UniformLateRecursion : UniformLateRecursion.{v} := by
    from_step (late_recursion_of ‹_› ‹_› ‹_›)
  have h_LevelTests : LevelTests.{v} := by from_step (levelTests_of_range ‹_›)
  have h_FailedTouchOffset : FailedTouchOffset.{v} := by from_step (offset_of_levels ‹_›)
  have h_FailedTests : FailedTests.{v} := by from_step (failedTestsSupply ‹_›)
  have h_UniformTouchSurgery : UniformTouchSurgery.{v} := by from_step (touch_surgery ‹_› ‹_› ‹_›)
  have h_UniformTouchRecursion : UniformTouchRecursion.{v} := by
    from_step (recursion_of_surgery ‹_›)
  have h_UniformTouchTime : UniformTouchTime.{v} := by from_step (time_of_recursion ‹_›)
  have h_CountRecursion : CountRecursion.{v} := by from_step (count_recursion ‹_› ‹_› ‹_›)
  have h_UniformWinnerCount : UniformWinnerCount.{v} := by from_step (winner_of_recursion ‹_›)
  have h_UniformTouchCount : UniformTouchCount.{v} := by from_step (count_of_parts ‹_› ‹_› ‹_›)
  have h_UniformExcessWeights : UniformExcessWeights.{v} := by
    from_step (spatialMomentsSupply ‹_› ‹_› ‹_›)
  have h_UniformSpatialMoments : UniformSpatialMoments.{v} := by from_step (spatial_moments ‹_› ‹_›)
  have h_UniformFlatOscillation : UniformFlatOscillation.{v} := by
    from_step (profile_upper_of_spatial ‹_›)
  have h_UniformProfileUpper : UniformProfileUpper.{v} := by from_step (profile_of_flat ‹_›)
  have h_UniformDisplacement : UniformDisplacement.{v} := by
    from_step (Displace.displacement ‹_› ‹_›)
  have h_UniformDirections : UniformDirections.{v} := by
    from_step (Comparison.directions_of ‹_› ‹_›)
  have h_UniformScale : UniformScale.{v} := by from_step (scaleSupply ‹_›)
  have h_UniformCommonStart : UniformCommonStart.{v} := by
    from_step (Comparison.commonStart_of ‹_› ‹_› ‹_›)
  have h_UniformProfileGradient : UniformProfileGradient.{v} := by
    from_step (Comparison.profileGradient_of ‹_› ‹_› ‹_›)
  have h_UniformSetGain : UniformSetGain.{v} := by from_step uniformSetGain
  have h_UniformEnergyGain : UniformEnergyGain.{v} := by from_step (energy_gain ‹_›)
  have h_UniformProfileLower : UniformProfileLower.{v} := by from_step (profile_lower ‹_› ‹_›)
  have h_UniformDeviation : UniformDeviation.{v} := by
    from_step (uniformDeviation ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformShortfall : UniformShortfall.{v} := by from_step (uniformShortfall ‹_› ‹_› ‹_› ‹_›)
  have h_UniformScaleRatio : UniformScaleRatio.{v} := by from_step (uniformScaleRatio ‹_› ‹_› ‹_›)
  have h_CutGradients : CutGradients.{v} := by from_step (cutGradients_of_gap ‹_›)
  have h_CutWitness : CutWitness.{v} := by from_step (CutWitness.cutWitness ‹_›)
  have h_UniformMotion : UniformMotion.{v} := by from_step (motionSupply ‹_› ‹_› ‹_›)
  have h_UniformExcess : UniformExcess.{v} := by from_step (Excess.excessSupply ‹_› ‹_› ‹_› ‹_›)
  have h_UniformMotionMoments : UniformMotionMoments.{v} := by
    from_step (PathMotion.uniform_moments ‹_› ‹_› ‹_›)
  have h_UniformStripLoss : UniformStripLoss.{v} := by
    from_step (stripLossSupply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformDrop : Saving.UniformDrop.{v} := by from_step (Drop.uniformDrop ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformPowerRatio : UniformPowerRatio.{v} := by
    from_step (Saving.saving_of_drop ‹_› ‹_› ‹_› ‹_›)
  have h_UniformSupportLines : UniformSupportLines.{v} := by
    from_step (PathCost.uniformSupportLines ‹_› ‹_›)
  have h_UniformNesting : UniformNesting.{v} := by from_step (Shell.nestingSupply ‹_› ‹_› ‹_›)
  have h_UniformGoodRadius : UniformGoodRadius.{v} := by
    from_step (Radii.goodRadius ‹_› ‹_› ‹_› ‹_›)
  have h_UniformJoins : UniformJoins.{v} := by from_step (Joins.uniformJoins ‹_› ‹_› ‹_›)
  have h_UniformLongJoins : UniformLongJoins.{v} := by
    from_step (Joins.uniformLongJoins ‹_› ‹_› ‹_›)
  have h_UniformCostTilted : UniformCostTilted.{v} := by
    from_step (PathCost.uniformCostTilted ‹_› ‹_› ‹_›)
  have h_UniformDualCost : UniformDualCost.{v} := by from_step (PathCost.uniformDualCost ‹_› ‹_›)
  have h_UniformCostLower : UniformCostLower.{v} := by
    from_step (PathCost.uniformCostLower ‹_› ‹_› ‹_›)
  have h_UniformGridCost : UniformGridCost.{v} := by
    from_step (gridCostSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformTiltedVariance : UniformTiltedVariance.{v} := by
    from_step (tiltedVarianceSupply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformTiltedMean : UniformTiltedMean.{v} := by
    from_step (tiltedMeanSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformTiltedBound : UniformTiltedBound.{v} := by
    from_step (TiltedBound.uniform_bound ‹_› ‹_› ‹_›)
  have h_UniformBins : UniformBins.{v} := by from_step (Bins.uniformBins ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformCosts : UniformCosts.{v} := by from_step (Costs.costSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformRepeat : UniformRepeat.{v} := by from_step (repeatSupply ‹_› ‹_› ‹_›)
  have h_UniformReturnGain : UniformReturnGain.{v} := by
    from_step (returnGainSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformBoxGain : UniformBoxGain.{v} := by from_step (boxGainSupply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_HalfJoins : FreeScores.HalfJoins.{v} := by from_step (FreeScores.half_joins ‹_›)
  have h_UniformFreeScores : UniformFreeScores.{v} := by
    from_step (FreeScores.free_of_joins ‹_› ‹_› ‹_› ‹_›)
  have h_UniformSharedLaunch : UniformSharedLaunch.{v} := by
    from_step (SharedLaunch.shared_launch_supply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformMeetingCount : UniformMeetingCount.{v} := by from_step (meetingCount ‹_› ‹_›)
  have h_UniformOrdinary : UniformOrdinary.{v} := by from_step (Ordinary.ordinarySupply ‹_› ‹_› ‹_›)
  have h_UniformShell : UniformShell.{v} := by from_step (Shell.shellSupply ‹_› ‹_› ‹_› ‹_›)
  have h_UniformShellCount : UniformShellCount.{v} := by from_step uniformShellCount
  have h_UniformCutCount : UniformCutCount.{v} := by
    from_step (NearCuts.cutCountSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformCutWeights : UniformCutWeights.{v} := by
    from_step (NearCuts.cutWeightSupply ‹_› ‹_› ‹_›)
  have h_UniformCostPieces : UniformCostPieces.{v} := by from_step (PathCost.uniformCostPieces ‹_›)
  have h_UniformPanels : UniformPanels.{v} := by from_step (Contenders.panelSupply ‹_› ‹_› ‹_› ‹_›)
  have h_UniformWideDiameter : UniformWideDiameter.{v} := by
    from_step (Contenders.contenderSupply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformDiameter : UniformDiameter.{v} := by
    from_step (Contenders.uniformDiameter_of_wide ‹_›)
  have h_UniformLoss : UniformLoss.{v} := by from_step (Contenders.lossSupply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformMeet : UniformMeet.{v} := by from_step (Meet.meet_supply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformCommon : UniformCommon.{v} := by from_step (Meet.common_supply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformLateCuts : UniformLateCuts.{v} := by
    from_step (NearCuts.lateCutSupply ‹_› ‹_› ‹_› ‹_›)
  have h_UniformLines : UniformLines.{v} := by
    from_step (Strip.strip_lines_supply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformCutMatch : UniformCutMatch.{v} := by from_step (cutMatchSupply ‹_› ‹_›)
  have h_CutRejoin : CutRejoin.{v} := by from_step cutRejoin
  have h_UniformCutRadii : UniformCutRadii.{v} := by from_step (cutRadiiSupply ‹_› ‹_› ‹_› ‹_›)
  have h_UniformBoxLoss : UniformBoxLoss.{v} := by from_step (boxLossSupply ‹_› ‹_› ‹_› ‹_›)
  have h_UniformBandWeights : UniformBandWeights.{v} := by
    from_step (Interior.bandWeightsSupply ‹_› ‹_› ‹_› ‹_›)
  have h_UniformWide : UniformWide.{v} := by
    from_step (Contenders.contenderSupply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformMiddleCover : UniformMiddleCover.{v} := by
    from_step (Interior.middleCoverSupply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformMiddleGap : UniformMiddleGap.{v} := by from_step (Interior.middleGapSupply ‹_› ‹_›)
  have h_UniformCloseLimit : UniformCloseLimit.{v} := by
    from_step (Interior.closeLimitSupply ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformInside : UniformInside.{v} := by
    from_step (Interior.insideSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformCutMeetings : UniformCutMeetings.{v} := by
    from_step (cutMeetingsSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformOptions : UniformOptions.{v} := by
    from_step (cutOptionsSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformShellTests : UniformShellTests.{v} :=
    ShellTests.shellTests ‹_› uniformShellCount.{0} ‹_›
  exact ⟨h_UniformScale, h_UniformPowerRatio, h_UniformCutWeights, h_UniformLateCuts,
    h_UniformOptions, h_UniformCutMeetings, h_UniformCutMatch, h_UniformShellTests,
    h_UniformFlatOscillation, h_UniformProfileUpper, h_UniformDisplacement, h_UniformDirections,
    h_UniformProfileGradient, h_UniformProfileLower, h_UniformDeviation, h_UniformScaleRatio,
    h_UniformLoss⟩

/-- **T:mix-order at every fraction 0 < α ≤ 1**: the seven clauses with constants chosen before
the fraction. It has no hypothesis. The units come in their order. D11 works on the space of
the clocks, so its inputs are taken in the lowest universe. -/
theorem positiveOrder : PositiveOrder.{v} := by
  have h_UniformDeterminant : UniformDeterminant.{v} := by
    obtain ⟨hScale, hPower, hWeights, hLate, hOptions, hMeetings, hMatch, hTests, -⟩ :=
      before_determinant.{0}
    have hRadii : UniformRadii :=
      TetrominoDeposition.Mix.radiiSupply hScale hOptions hMeetings hMatch hTests
    exact determinantSupply hScale hPower hWeights hLate hRadii
  obtain ⟨h_UniformScale, h_UniformPowerRatio, h_UniformCutWeights, h_UniformLateCuts, -, -, -, -,
    h_UniformFlatOscillation, h_UniformProfileUpper, h_UniformDisplacement, h_UniformDirections,
    h_UniformProfileGradient, h_UniformProfileLower, h_UniformDeviation, h_UniformScaleRatio,
    h_UniformLoss⟩ :=
    before_determinant.{v}
  have h_UniformRestriction : UniformRestriction.{v} := by
    from_step (Restrict.uniformRestriction ‹_›)
  have h_UniformResponse : UniformResponse.{v} := by from_step (responseSupply ‹_› ‹_› ‹_›)
  have h_UniformDoubling : UniformDoubling.{v} := by from_step (doublingSupply ‹_› ‹_› ‹_› ‹_›)
  have h_PriceIdentitiesParam : Exchange.PriceIdentitiesParam := by
    from_step Exchange.priceIdentitiesParam
  have h_UniformCutMass : UniformCutMass.{v} := by from_step (NearCuts.mass_of ‹_› ‹_› ‹_›)
  have h_UniformCutMeeting : UniformCutMeeting.{v} := by from_step (NearCuts.meeting_of ‹_› ‹_› ‹_›)
  have h_UniformWeights : UniformWeights.{v} := by from_step (weightsSupply ‹_› ‹_› ‹_›)
  have h_UniformMixed : UniformMixed.{v} := by from_step (mixedSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformMaxima : UniformMaxima.{v} := by
    from_step (maximaSupply ‹_› ‹_› ‹_› ‹_› ‹_› ‹_› ‹_›)
  have h_UniformResponseOrder : UniformResponseOrder.{v} := by
    from_step (responseOrderSupply ‹_› ‹_› ‹_›)
  have h_UniformCube : UniformCube.{v} := by from_step (cubeSupply ‹_› ‹_›)
  from_step (orderSupply ‹_› ‹_› ‹_› ‹_› ‹_›)

end TetrominoDeposition.Mix
