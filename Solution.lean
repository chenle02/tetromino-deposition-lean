/- Each statement is proved from the corresponding theorem of the library. -/
import ChallengeDefs
import TetrominoDeposition.Cell.FixedComparison.Closure
import TetrominoDeposition.Cell.FixedScale.Closure
import TetrominoDeposition.Cell.FixedSpaceClosure
import TetrominoDeposition.Endgame.LineOrderClosure
import TetrominoDeposition.FiniteRing.AnchorWidthClosure
import TetrominoDeposition.FiniteRing.RateClassificationClosure
import TetrominoDeposition.FiniteRing.WidthLimit.Closure
import TetrominoDeposition.FixedLine.FixedGain
import TetrominoDeposition.FixedLine.Position
import TetrominoDeposition.Goe.UniverseClosure
import TetrominoDeposition.Later.Basic.RingIndependence
import TetrominoDeposition.Later.ExitUp.Closure
import TetrominoDeposition.LineVariance.Closure
import TetrominoDeposition.Mix.MixOrder
import TetrominoDeposition.Mix.NoSpatialLimitProof
import TetrominoDeposition.Mix.PowerUpperProof
import TetrominoDeposition.Mix.PowerVelocityProof
import TetrominoDeposition.Mix.SingleVarianceProof
import TetrominoDeposition.Mix.UniformLower.Closure
import TetrominoDeposition.Ring.RcPowersClosure
import TetrominoDeposition.Ring.RcScalesAll
import TetrominoDeposition.Ring.Sign.Closure
import TetrominoDeposition.Ring.VarianceProof
import TetrominoDeposition.TwoPieces.ShOrder

open MeasureTheory

namespace TetrominoBridge

/-- The two inductive predicates describe the same finite routes. -/
theorem route_iff {n : TetrominoDepositionDefs.Graphical.Counts} {b : TetrominoDepositionDefs.Graphical.Marks}
    {s : TetrominoDepositionDefs.Graphical.Time} {x : ℤ}
    {w : Set TetrominoDepositionDefs.Graphical.Time} {cs : List ℤ} {y q : ℤ} :
    TetrominoDepositionDefs.Graphical.Route n b s x w cs y q ↔
      TetrominoDeposition.Graphical.Route n b s x w cs y q := by
  constructor
  · intro h
    induction h with
    | stop none => exact TetrominoDeposition.Graphical.Route.stop none
    | step hu fire hit last read _ ih =>
      exact TetrominoDeposition.Graphical.Route.step hu fire hit last read ih
  · intro h
    induction h with
    | stop none => exact TetrominoDepositionDefs.Graphical.Route.stop none
    | step hu fire hit last read _ ih =>
      exact TetrominoDepositionDefs.Graphical.Route.step hu fire hit last read ih

theorem route_eq : @TetrominoDepositionDefs.Graphical.Route = @TetrominoDeposition.Graphical.Route := by
  funext n b s x w cs y q
  exact propext route_iff

theorem weightsAt_eq :
    @TetrominoDepositionDefs.Cell.weightsAt = @TetrominoDeposition.Cell.weightsAt := by
  funext n b s t x y
  simp only [TetrominoDepositionDefs.Cell.weightsAt, TetrominoDeposition.Cell.weightsAt, route_eq]

theorem passage_eq :
    @TetrominoDepositionDefs.Cell.passage = @TetrominoDeposition.Cell.passage := by
  funext n b s t x y
  unfold TetrominoDepositionDefs.Cell.passage TetrominoDeposition.Cell.passage
  rw [weightsAt_eq]

/-- The score with the physical output fixed. `EndFixed` is replaced at its constructor. -/
theorem lineScore_eq (n : TetrominoDepositionDefs.Graphical.Counts)
    (b : TetrominoDepositionDefs.Graphical.Marks) (z : ℤ)
    (w : TetrominoDepositionDefs.Cell.Window) (u : ℝ) :
    TetrominoDepositionDefs.Cell.lineScore n b z w .output u =
      TetrominoDeposition.Cell.lineScore n b z w .output u := by
  simp only [TetrominoDepositionDefs.Cell.lineScore, TetrominoDepositionDefs.Cell.choices,
    passage_eq]
  rfl

theorem velocity_eq :
    @TetrominoDepositionDefs.Cell.velocity = @TetrominoDeposition.Cell.velocity := by
  funext Ω _ P N B u
  simp only [TetrominoDepositionDefs.Cell.velocity, TetrominoDepositionDefs.Cell.lineSpeed,
    TetrominoDepositionDefs.Cell.scoreFromZero, lineScore_eq]
  rfl

/-- The recursive readers agree at each finite depth. -/
theorem trunc_eq :
    @TetrominoDepositionDefs.Graphical.trunc = @TetrominoDeposition.Graphical.trunc := by
  funext A F n b s T h k x w
  induction k generalizing x w with
  | zero => simp only [TetrominoDepositionDefs.Graphical.trunc, TetrominoDeposition.Graphical.trunc]
  | succ k ih =>
    simp only [TetrominoDepositionDefs.Graphical.trunc, TetrominoDeposition.Graphical.trunc, ih]
    rfl

theorem flow_eq :
    @TetrominoDepositionDefs.Graphical.flow = @TetrominoDeposition.Graphical.flow := by
  funext A F n b s h T x
  simp only [TetrominoDepositionDefs.Graphical.flow, TetrominoDepositionDefs.Graphical.readAt, trunc_eq]
  rfl

theorem tiltedMean_eq :
    @TetrominoDepositionDefs.Goe.tiltedMean = @TetrominoDeposition.Goe.tiltedMean := by
  funext Ω _ P N B ν m z
  simp only [TetrominoDepositionDefs.Goe.tiltedMean, TetrominoDepositionDefs.Endgame.height, flow_eq]
  rfl

theorem response_eq.{u} :
    TetrominoDepositionDefs.Goe.ResponseAt.{u} = TetrominoDeposition.Goe.ResponseAt.{u} := by
  funext α D Λ
  simp only [TetrominoDepositionDefs.Goe.ResponseAt, TetrominoDepositionDefs.Goe.slopeResponse,
    tiltedMean_eq, TetrominoDepositionDefs.Endgame.height, flow_eq]
  rfl

theorem lineHeight_eq :
    @TetrominoDepositionDefs.LineVariance.lineHeight =
      @TetrominoDeposition.LineVariance.lineHeight := by
  funext n b t x
  simp only [TetrominoDepositionDefs.LineVariance.lineHeight, flow_eq]
  rfl

theorem lineVariance_eq :
    @TetrominoDepositionDefs.LineVariance.lineVariance =
      @TetrominoDeposition.LineVariance.lineVariance := by
  funext Ω _ P N B t
  simp only [TetrominoDepositionDefs.LineVariance.lineVariance, lineHeight_eq]
  rfl

end TetrominoBridge

theorem TetrominoDepositionAudit.TetrominoDeposition.Endgame.lineOrder.{u} :
    TetrominoDepositionDefs.Endgame.LineOrder.{u} :=
  _root_.TetrominoDeposition.Endgame.lineOrder.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Ring.rcPowers.{u} :
    TetrominoDepositionDefs.Ring.RcPowers.{u} :=
  by
    simp only [TetrominoDepositionDefs.Ring.RcPowers, TetrominoDepositionDefs.Ring.Crossover,
      TetrominoBridge.velocity_eq]
    exact _root_.TetrominoDeposition.Ring.rcPowers.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Goe.flatLaw.{u} :
    TetrominoDepositionDefs.Goe.FlatLawTarget.{u} :=
  by
    simp only [TetrominoDepositionDefs.Goe.FlatLawTarget, TetrominoDepositionDefs.Goe.FlatLaw,
      TetrominoBridge.response_eq]
    exact _root_.TetrominoDeposition.Goe.flatLaw.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Goe.flatLawAndVariance.{u} :
    TetrominoDepositionDefs.Goe.FlatLawAndVarianceTarget.{u} :=
  by
    simp only [TetrominoDepositionDefs.Goe.FlatLawAndVarianceTarget, TetrominoDepositionDefs.Goe.FlatLaw,
      TetrominoDepositionDefs.Goe.VarianceLawAt, TetrominoBridge.response_eq]
    exact _root_.TetrominoDeposition.Goe.flatLawAndVariance.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Mix.mixOrder.{u} :
    TetrominoDepositionDefs.Mix.MixOrderTarget.{u} :=
  _root_.TetrominoDeposition.Mix.mixOrder.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Later.Crossover.exitUp.{u} :
    TetrominoDepositionDefs.Later.Crossover.ExitUp.{u} :=
  _root_.TetrominoDeposition.Later.Crossover.exitUp.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Mix.noSpatialLimit.{u,v} :
    TetrominoDepositionDefs.Mix.NoSpatialLimit.{u,v} :=
  _root_.TetrominoDeposition.Mix.noSpatialLimit.{u,v}

theorem TetrominoDepositionAudit.TetrominoDeposition.Mix.singleVariance.{u} :
    TetrominoDepositionDefs.SingleVariance.{u} :=
  _root_.TetrominoDeposition.Mix.singleVariance.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Cell.fixedComparison.{u} :
    TetrominoDepositionDefs.Cell.FixedComparison.{u} :=
  by
    simp only [TetrominoDepositionDefs.Cell.FixedComparison,
      TetrominoDepositionDefs.Cell.CommonVelocityOn, TetrominoBridge.velocity_eq]
    exact _root_.TetrominoDeposition.Cell.fixedComparison.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Mix.powerVelocity.{u} :
    TetrominoDepositionDefs.Mix.PowerVelocityTarget.{u} :=
  _root_.TetrominoDeposition.Mix.powerVelocity.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Ring.ringVariance.{u} :
    TetrominoDepositionDefs.Ring.RingVarianceTarget.{u} :=
  _root_.TetrominoDeposition.Ring.ringVariance.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Later.Basic.ringIndependence.{u} :
    TetrominoDepositionDefs.Later.Basic.RingIndependence.{u} :=
  _root_.TetrominoDeposition.Later.Basic.ringIndependence.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.FiniteRing.anchorWidth.{u} :
    TetrominoDepositionDefs.FiniteRing.AnchorWidth.{u} :=
  _root_.TetrominoDeposition.FiniteRing.anchorWidth.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.FiniteRing.rateClassification.{u} :
    TetrominoDepositionDefs.FiniteRing.RateClassification.{u} :=
  _root_.TetrominoDeposition.FiniteRing.rateClassification.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.FiniteRing.widthLimit.{u,v} :
    TetrominoDepositionDefs.FiniteRing.WidthLimit.{u,v} :=
  by
    simp only [TetrominoDepositionDefs.FiniteRing.WidthLimit, TetrominoBridge.lineHeight_eq,
      TetrominoBridge.lineVariance_eq]
    exact _root_.TetrominoDeposition.FiniteRing.widthLimit.{u,v}

theorem TetrominoDepositionAudit.TetrominoDeposition.LineVariance.heightVarianceOnLine.{u} :
    TetrominoDepositionDefs.LineVariance.HeightVarianceOnLine.{u} :=
  by
    simp only [TetrominoDepositionDefs.LineVariance.HeightVarianceOnLine,
      TetrominoDepositionDefs.LineVariance.FiniteSecondMoment,
      TetrominoDepositionDefs.LineVariance.LogarithmicLower,
      TetrominoDepositionDefs.LineVariance.LinearUpper,
      TetrominoDepositionDefs.LineVariance.EveryJarLower, TetrominoBridge.lineHeight_eq,
      TetrominoBridge.lineVariance_eq]
    exact _root_.TetrominoDeposition.LineVariance.heightVarianceOnLine.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Ring.ringSign.{u} :
    TetrominoDepositionDefs.Ring.RingSignTarget.{u} :=
  _root_.TetrominoDeposition.Ring.ringSign.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.TwoPieces.shOrder.{u} :
    TetrominoDepositionDefs.TwoPieces.ShOrder.{u} :=
  _root_.TetrominoDeposition.TwoPieces.shOrder.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Mix.powerUpperAll.{u} :
    TetrominoDepositionDefs.Mix.PowerUpperTarget.{u} :=
  _root_.TetrominoDeposition.Mix.powerUpperAll.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Mix.uniformLower.{u} :
    TetrominoDepositionDefs.Mix.UniformLower.{u} :=
  _root_.TetrominoDeposition.Mix.uniformLower.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.FixedLine.fixedGain.{u} :
    TetrominoDepositionDefs.FixedLine.FixedGainTarget.{u} :=
  _root_.TetrominoDeposition.FixedLine.fixedGain.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.FixedLine.positionPower.{u} :
    TetrominoDepositionDefs.FixedLine.PositionTarget.{u} :=
  _root_.TetrominoDeposition.FixedLine.positionPower.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Cell.fixedSpace.{u} :
    TetrominoDepositionDefs.Cell.FixedSpace.{u} :=
  _root_.TetrominoDeposition.Cell.fixedSpace.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Cell.fixedScale.{u} :
    TetrominoDepositionDefs.Cell.FixedScale.{u} :=
  by
    simp only [TetrominoDepositionDefs.Cell.FixedScale, TetrominoDepositionDefs.Cell.CommonVelocityOn,
      TetrominoBridge.velocity_eq]
    exact _root_.TetrominoDeposition.Cell.fixedScale.{u}

theorem TetrominoDepositionAudit.TetrominoDeposition.Ring.rcScales.{u} :
    TetrominoDepositionDefs.Ring.RcScales.{u} :=
  by
    simp only [TetrominoDepositionDefs.Ring.RcScales, TetrominoDepositionDefs.Cell.CommonVelocityOn,
      TetrominoDepositionDefs.Ring.ScaleEstimates, TetrominoBridge.velocity_eq]
    exact _root_.TetrominoDeposition.Ring.rcScales.{u}
