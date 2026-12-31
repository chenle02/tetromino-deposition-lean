/- Le Chen. T:single-variance from one hypothesis, `ZeroExclusion`, proved in
Mix/SingleVarianceProof.lean: the exclusion half of the affine rays at the Brownian endpoint α = 0.
-/
module

public import TetrominoDeposition.Mix.CurvatureClosure
public import TetrominoDeposition.Mix.LowerScoresProof
public import TetrominoDeposition.Mix.ZeroStrip.Closure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

universe u

/-- `UniformCurvature` from the exclusion at α = 0. -/
theorem curvature_of_exclusion (hb : ZeroExclusion.{u}) : UniformCurvature.{u} :=
  curvature_of_zero zeroPaths hb

/-- **T:single-variance** from the exclusion at α = 0. -/
theorem single_of_exclusion (hb : ZeroExclusion.{u}) : SingleVariance.{u} :=
  single_of_zero zeroPaths hb lowerScoresSupplyEvery

end TetrominoDeposition.Mix
