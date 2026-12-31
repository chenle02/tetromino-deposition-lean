/-
Le Chen. The target `StationaryGradients` with only the invariance half of `LocalLimits` as a
hypothesis. No new mathematics: (c) is `averageTight` and the existence half of (d) is
`slopeLimit_exists`.
-/
module

public import TetrominoDeposition.Speed.StationaryGradientsPartial
public import TetrominoDeposition.Speed.AverageTight
public import TetrominoDeposition.Speed.SlopeLimitExists

@[expose] public section

namespace TetrominoDeposition.Speed

open Ages

/-- The invariance half of `LocalLimits`, exactly as in the clause. -/
def LocalLimitsInvariance.{v} : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω) (u : ℝ),
    NotInteriorAffine X.speed u →
      ∀ ν, SlopeLimit X u ν → SlopeInvariant X u ν ∧ SpatialMean ν

theorem localLimits_of_invariance.{v} (h : LocalLimitsInvariance.{v}) : LocalLimits.{v} :=
  fun Ω _ X u => ⟨slopeLimit_exists X u, h Ω X u⟩

/-- `StationaryGradients` from one clause, a hypothesis here, proved in
Speed/LipschitzFromReach.lean. -/
theorem stationaryGradients_of_invariance.{v} (h : LocalLimitsInvariance.{v}) :
    StationaryGradients.{v} :=
  stationaryGradients_of_open averageTight (localLimits_of_invariance h)

end TetrominoDeposition.Speed
