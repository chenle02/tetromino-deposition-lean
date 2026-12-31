/-
Le Chen. The join for the lower half of T:single-variance of plan (c): `LogLower` from `PaySum`.
Unit F4 gives `lower_of`, F0 gives `exitBand`, and F2 gives `UniformLog` from `PaySum`.
-/
module

public import TetrominoDeposition.Mix.PowerTarget
public import TetrominoDeposition.Mix.LogTarget
import TetrominoDeposition.Mix.LogLower
import TetrominoDeposition.Mix.BandPhysical

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- **Statement E, the lower half,** from the logarithmic gain. -/
theorem lower_from_log (h : UniformLog.{v}) : LogLower.{v} := lower_of h exitBand

end TetrominoDeposition.Mix
