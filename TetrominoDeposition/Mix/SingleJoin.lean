/-
Le Chen. The join of T:single-variance (T:mix-order at one time): the variance bounds for one origin
rest on two inputs, the strict convexity of the speed near zero (`UniformCurvature`) and the
list of lower scores (`LowerScoresSupplyEvery`). Book, Chapters 15 and 19.
-/
module

public import TetrominoDeposition.Mix.LowerClosure
public import TetrominoDeposition.Mix.TouchClosure
public import TetrominoDeposition.Mix.KSecantClosure
public import TetrominoDeposition.Mix.ModulusBend
public import TetrominoDeposition.Mix.GapTarget
public import TetrominoDeposition.Mix.CurvatureTarget
public import TetrominoDeposition.Mix.LowerScoresEveryTarget
public import TetrominoDeposition.Mix.SlopeRange.SlopeEngine
public import TetrominoDeposition.Mix.PlainSpace.Closure
public import TetrominoDeposition.Mix.LocalMotion.Motion
public import TetrominoDeposition.Mix.LocalMotion.Plain
public import TetrominoDeposition.Mix.SlopeRange.RangeBridge
import TetrominoDeposition.Mix.FastPathRate.Scale
import TetrominoDeposition.Mix.GoodChangeEvery
import TetrominoDeposition.Mix.ReturnEvery
import TetrominoDeposition.Mix.AgesInputs
import TetrominoDeposition.Mix.UpperJoin
import TetrominoDeposition.Mix.PaySumClosure

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- The strict saving without hypotheses. -/
theorem uniformSaving : UniformSaving.{v} := saving_from_pay paySum

/-- The modulus of the speed at zero, without hypotheses. -/
theorem uniformModulus : UniformModulus.{v} := modulus_of uniformSaving uniformLog

/-- The upper bound for the speed near zero, without hypotheses. -/
theorem uniformSpeedUpper : UniformSpeedUpper.{v} := speedUpper_of uniformSaving uniformLog

/-- The case b = 1 of the spatial test. -/
theorem slopeOne_of (h : UniformSpatialSlope.{v}) : UniformSpatialSlopeOne.{v} := by
  obtain ⟨p,hp,h⟩ := h
  refine ⟨p,hp,fun om h₀ h₁ => ?_⟩
  obtain ⟨C,c,hC,hc,h⟩ := h om h₀ h₁
  exact ⟨C,c,hC,hc,fun α hα => h α hα 1 one_pos le_rfl⟩

/-- The range of the flat score from the gap alone. -/
theorem range_of_gap (hg : UniformGap.{v}) : UniformRange.{v} :=
  uniformRange_of_slopeOne (slopeOne_of
    (SlopeRange.uniformSpatialSlope_of_kSecantsAll (ksecants_of uniformModulus hg)))

/-- The rate of the sticky score from the gap alone. -/
theorem rate_of_gap (hg : UniformGap.{v}) : UniformStickyRate.{v} :=
  FastPathRate.stickyRate_of_motion (LocalMotion.motionPlain_of uniformSpeedUpper
    (PlainSpace.spatialPlain_of (ksecants_of uniformModulus hg)))

/-- The time near a tie (E:mix-5) from the gap and the return tests. -/
theorem touch_of_gap (hg : UniformGap.{v}) (hr : UniformReturnEvery.{v}) :
    UniformTouchTime.{v} :=
  have hs := SlopeRange.uniformSpatialSlope_of_kSecantsAll (ksecants_of uniformModulus hg)
  touch_time_of_tests hs (LocalMotion.motionCover_of uniformSpeedUpper hs) (range_of_gap hg)
    (goodChangeSupplyEvery (rate_of_gap hg) hr)

/-- T:single-variance from the gap of the speed and the return tests. -/
theorem single_of_gap (hg : UniformGap.{v}) (hr : UniformReturnEvery.{v}) :
    SingleVariance.{v} :=
  single_of_touch (touch_of_gap hg hr) (range_of_gap hg)

/-- **T:single-variance** from its two remaining inputs. -/
theorem single_of_open (hc : UniformCurvature.{v}) (hl : LowerScoresSupplyEvery.{v}) :
    SingleVariance.{v} :=
  have hg : UniformGap.{v} := AgesAll.uniformGap_of_modulus uniformModulus hc
  have rate := rate_of_gap hg
  single_of_gap hg (uniformReturnSupplyEvery rate (hl rate))

end TetrominoDeposition.Mix
