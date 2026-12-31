/-
Le Chen. Averages of squares from a list with distant independence. Book, Chapter 16
(E:tt-squares).
-/
module

public import TetrominoDeposition.Cell.SquareBlocksTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

universe u

/-- `ProfileInput` is used for the translation of the profile, which moves
`StepVariance` to a block at any site. The list from `SquareBlocks` supplies the
fourth moments and the bound on covariances. -/
def SquaresSupply : Prop :=
  ∀ (μ : Law) [IsProbabilityMeasure μ] (δ : ℝ) (D : ℝ≥0),
    ProfileInput μ → StepVariance μ δ D → Cell.SquareBlocks.{u} μ → Squares μ δ D

end TetrominoDeposition.Gaussian
