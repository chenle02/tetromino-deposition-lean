/-
Le Chen. Statement only: E:mix-39 with one choice of exponents and
constants for all fractions 0 < α ≤ 1 (P:mix-u-x, E:mix-u-x-X, and P:mix-c5). Book, Chapter
19.
-/
module

public import TetrominoDeposition.Mix.DeterminantTarget
public import TetrominoDeposition.Mix.CutMassTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- **P:mix-u-x and P:mix-c5**, the three estimates for the weights. The determinant fixes ζ, the
meeting weight then fixes b, and the bound for the price weight is used at ε = b/2. The gap exponent
is the least of the three. -/
def WeightsSupply.{v} : Prop :=
  UniformDeterminant.{v} → UniformCutMass.{v} → UniformCutMeeting.{v} → UniformWeights.{v}

end TetrominoDeposition.Mix
