/-
Le Chen. A single Gaussian step variance and a pinned walk at all lengths. G04, Book, Chapter
16.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

/-- Keep the mixed estimate at the reduced exponent. The variance in
StepVariance is positive and is the variance of every step of the same
walk. Neither the variance nor the walk law depends on the length. -/
def CommonWalkSupply : Prop :=
  ∀ (μ : Law) [IsProbabilityMeasure μ] (δ : ℝ), 0 < δ →
    ProfileInput μ → Mixed μ δ →
    let δ₀ : ℝ := min δ (1/2)
    0 < δ₀ ∧ δ₀ ≤ 1/2 ∧ Mixed μ δ₀ ∧
      ∃ (D : ℝ≥0) (ν : Law), StepVariance μ δ₀ D ∧ IsProbabilityMeasure ν ∧ Walk ν D

end TetrominoDeposition.Gaussian
