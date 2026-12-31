/-
Le Chen. The statements that waited for `ZeroStationary`, without hypotheses: the exclusion at
the Brownian endpoint, `UniformCurvature` and T:single-variance.
-/
module

public import TetrominoDeposition.Mix.SingleStationary
public import TetrominoDeposition.Mix.ZeroStationaryProof
public import TetrominoDeposition.Mix.BrownianStrictJoin
public import TetrominoDeposition.Mix.SetGainClosure

@[expose] public section

namespace TetrominoDeposition.Mix

universe u

/-- At α = 0 every affine interval of the speed lies in an affine ray. -/
theorem zeroExclusion : ZeroExclusion.{u} := zeroExclusion_of zeroStationary

/-- The speed at α = 0 is strictly convex near zero. -/
theorem brownianStrict : BrownianStrict.{u} := brownianStrict_of_exclusion zeroExclusion

/-- The curvature of the speed near slope zero, with one constant for all fractions. -/
theorem uniformCurvature : UniformCurvature.{u} := curvature_of_exclusion zeroExclusion

/-- The gain of a set of outputs, with one constant for all fractions. -/
theorem uniformSetGain : UniformSetGain.{u} := uniformSetGain_of_exclusion zeroExclusion

/-- **T:single-variance.** -/
theorem singleVariance : SingleVariance.{u} := single_of_stationary zeroStationary

end TetrominoDeposition.Mix
