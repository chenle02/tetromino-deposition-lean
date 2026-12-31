/-
Le Chen. Statement only: L:mix-mixed, from the two exchanged weights to
the mixed moment of the stationary profile, with constants common to all fractions 0 < α ≤ 1.
Book, Chapter 19.
-/
module

public import TetrominoDeposition.Mix.MixedTarget
public import TetrominoDeposition.Mix.WeightsTarget
public import TetrominoDeposition.Mix.ShortfallTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- **L:mix-mixed.** The mixed moment E:mix-37 from the scale and its growth (E:mix-2, E:mix-14),
the two moment bounds E:mix-9, the coupling E:mix-12, the square identity of P:mix-c4 and the
three estimates E:mix-39 for the weights. The lower bound for the profile is not used. -/
def MixedSupply.{v} : Prop :=
  UniformScale.{v} → UniformScaleRatio.{v} → UniformFlatOscillation.{v} →
    UniformProfileUpper.{v} → UniformProfileGradient.{v} → Exchange.PriceIdentitiesParam.{v} →
      UniformWeights.{v} → UniformMixed.{v}

end TetrominoDeposition.Mix
