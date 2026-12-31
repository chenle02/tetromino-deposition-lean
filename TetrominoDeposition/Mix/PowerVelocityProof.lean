/-
Le Chen. T:power-velocity, the proof: the gap estimate at positive fractions and the common
band, put into the covering argument. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.PowerVelocityTarget
import TetrominoDeposition.Mix.PowerVelocity.Closure
import TetrominoDeposition.Mix.PowerVelocity.CommonBand
import TetrominoDeposition.Mix.PowerVelocity.PositiveGap

@[expose] public section

namespace TetrominoDeposition.Mix

universe u

/-- **T:power-velocity.** -/
theorem powerVelocity : PowerVelocityTarget.{u} :=
  PowerVelocity.powerVelocity_of PowerVelocity.positiveGap PowerVelocity.commonBand

end TetrominoDeposition.Mix
