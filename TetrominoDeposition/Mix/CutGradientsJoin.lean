/-
Le Chen. `CutGradients` with the uniform gap as the only input.
-/
module

public import TetrominoDeposition.Mix.CutGradientsProof
public import TetrominoDeposition.Mix.SingleJoin

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- The motion bound of L:mix-a12 from the uniform gap. -/
theorem motionPlain_of_gap (hg : UniformGap.{v}) : UniformMotionPlain.{v} :=
  LocalMotion.motionPlain_of uniformSpeedUpper (PlainSpace.spatialPlain_of (ksecants_of uniformModulus hg))

/-- L:mix-a15 with E:mix-23 from the uniform gap. -/
theorem cutGradients_of_gap (hg : UniformGap.{v}) : CutGradients.{v} :=
  CutGradientsProof.cutGradients_of (motionPlain_of_gap hg)

end TetrominoDeposition.Mix
