/-
Le Chen. The implications from the inputs: L:mix-grid, L:mix-a38,
L:mix-tilt and L:mix-a40. Statement only. The conclusions are in `Mix/TiltedTarget.lean`.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.TiltedTarget
public import TetrominoDeposition.Mix.PathCostTarget
public import TetrominoDeposition.Mix.JoinsTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- L:mix-grid, from L:mix-dual, the lower bound E:mix-45 and the joins L:mix-a35, L:mix-a36. -/
def GridCostSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDualCost.{v} → UniformCostLower.{v} →
  UniformJoins.{v} → UniformLongJoins.{v} → UniformGridCost.{v}

/-- L:mix-a38, from L:mix-grid and the bounds of L:mix-a33 at a tilt. -/
def TiltedVarianceSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDualCost.{v} → UniformCostTilted.{v} →
  UniformGridCost.{v} → UniformTiltedVariance.{v}

/-- L:mix-tilt, from L:mix-a38, L:mix-a36 and the bounds of L:mix-a33 at a tilt. The deficit and the
speed limit of L:power-score are proved and are not named here. -/
def TiltedMeanSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformDualCost.{v} → UniformCostTilted.{v} →
  UniformLongJoins.{v} → UniformTiltedVariance.{v} → UniformTiltedMean.{v}

/-- L:mix-a40, from L:mix-tilt. The scale and its ratios pass from r to a length r' ≤ 2 r. -/
def TiltedBoundSupply.{v} : Prop :=
  UniformScale.{v} → UniformPowerRatio.{v} → UniformTiltedMean.{v} → UniformTiltedBound.{v}

/-- The unit C5. -/
def TiltedSupply.{v} : Prop :=
  GridCostSupply.{v} ∧ TiltedVarianceSupply.{v} ∧ TiltedMeanSupply.{v} ∧ TiltedBoundSupply.{v}

end TetrominoDeposition.Mix
