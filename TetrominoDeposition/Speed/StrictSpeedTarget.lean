/-
Le Chen. Strict speed at zero, for the consumers of P:power-strict. Book, Chapter 14 (interior
to no affine interval, P:power-strict at a fixed positive fraction).
-/
module

public import TetrominoDeposition.Speed.StationaryGradientsTarget
public import TetrominoDeposition.Cell.PhysicalScaleTarget

@[expose] public section

open MeasureTheory

namespace TetrominoDeposition.Speed

open Ages

universe u

/-- Slope zero is interior to no interval on which the sticky speed is
affine: the premise of `LocalLimits` at u = 0. -/
def ZeroNotAffine : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (X : Diagram Ω), NotInteriorAffine X.speed 0

/-- The common physical velocity gains speed strictly at every positive
slope. The fraction is fixed and positive; no uniform margin is claimed. -/
def StrictSpeedGainSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ v : ℝ → ℝ,
    Cell.CommonVelocityOn.{u} α v → Cell.StrictSpeedGain v

end TetrominoDeposition.Speed
