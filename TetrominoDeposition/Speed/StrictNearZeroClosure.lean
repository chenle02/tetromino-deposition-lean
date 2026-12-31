/-
Le Chen. Strict convexity of the speed near zero at a fixed positive fraction, with every
affine interval contained in an affine ray. Book, Chapter 14 (P:power-strict). Statement.
-/
module

public import TetrominoDeposition.Speed.RaysFinish.Closure
public import TetrominoDeposition.Speed.StrictClauses
public import TetrominoDeposition.Speed.AffineTimesProof
public import TetrominoDeposition.Speed.LipschitzFromReach
public import TetrominoDeposition.Speed.ListCount.Closure
public import TetrominoDeposition.Speed.NegativeDriftSum.Closure
public import TetrominoDeposition.Speed.AffineTails.Closure
public import TetrominoDeposition.Speed.RaysPaths.Closure
public import TetrominoDeposition.Speed.RaysAssembly.Ends.Proof
public import TetrominoDeposition.Speed.AffineCombination.Closure
public import TetrominoDeposition.Speed.RaysCost.Closure

@[expose] public section

namespace TetrominoDeposition.Speed

open Ages

universe u

/-- Every nontrivial affine interval of the speed lies in an affine ray. -/
theorem affineRays (α : unitInterval) (hα : 0 < (α : ℝ)) :
    AtFraction.{u} α (fun X => AffineRays X.speed) :=
  affineRays_of affineTimes affineTails stationaryGradients listCount negativeDriftSum
    affinePaths affineEnds affineCombination affineCost α hα

/-- P:power-strict at a fixed positive fraction, the statement. -/
theorem strictNearZero : StrictNearZero.{u} :=
  strictNearZero_of_rays affineRays

end TetrominoDeposition.Speed
