/-
Le Chen. T:single-variance from `ZeroStationary`, the statement of L:power-invariant at the Brownian
endpoint α = 0. The exclusion half of the affine rays is `zeroExclusion_of`.
-/
module

public import TetrominoDeposition.Mix.SingleClosure
public import TetrominoDeposition.Mix.ZeroExclude.Closure

@[expose] public section

namespace TetrominoDeposition.Mix

universe u

/-- **T:single-variance** from the stationary laws at α = 0. -/
theorem single_of_stationary (stat : ZeroStationary.{u}) : SingleVariance.{u} :=
  single_of_exclusion (zeroExclusion_of stat)

end TetrominoDeposition.Mix
