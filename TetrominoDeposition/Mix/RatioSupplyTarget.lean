/-
Le Chen. Statement only: the inputs of L:mix-n-39 and L:mix-n-41 by name.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.RatioTarget
public import TetrominoDeposition.Mix.PathMotionTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- L:mix-n-39 from the scale (B9), the flat oscillation (B6b), the displacement (B7) and the first
bound of L:mix-motion (C1). -/
def ExcessSupply.{v} : Prop :=
  UniformScale.{v} → UniformFlatOscillation.{v} → UniformDisplacement.{v} → UniformMotion.{v} →
    UniformExcess.{v}

/-- L:mix-n-41 and E:mix-43 from L:mix-n-39, L:mix-a9 (B9), L:mix-motion and L:mix-a31 (C1). -/
def PowerSavingSupply.{v} : Prop :=
  UniformScale.{v} → UniformDeviation.{v} → UniformScaleRatio.{v} → UniformMotion.{v} →
  UniformMotionMoments.{v} → UniformStripLoss.{v} → UniformExcess.{v} →
    UniformPowerSaving.{v} ∧ UniformPowerRatio.{v}

end TetrominoDeposition.Mix
