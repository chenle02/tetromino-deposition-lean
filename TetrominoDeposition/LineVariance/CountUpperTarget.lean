/-
Le Chen. B4 for T:line-variance, statement only. Fixed-count counterpart of Chapter 12.
-/
module

public import TetrominoDeposition.LineVariance.MeanSlopeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- Pointwise estimate from the long averages. Only this bound divides by √p. -/
def PointwiseSlopeBound : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    0 < interactionMass μ → ∀ j : ℕ,
      countSlope L μ j ≤ 136 / Real.sqrt (interactionMass μ)

/-- Excess per unit of count time, including the vertical case p = 0. -/
def ExcessDriftBound : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ j : ℕ, 0 ≤ excessDrift L μ j ∧
      excessDrift L μ j ≤ 1376 * Real.sqrt (interactionMass μ)

/-- Sum of uncentered second moments over the n reverse insertion ranks.
The suffix has k letters and the prefix has n−1−k. -/
def reverseSquares (L : ℕ) [NeZero L] (μ : Measure Mark) (n : ℕ) : ℝ :=
  ∑ k ∈ Finset.range n, avg L μ k (fun v =>
    ∫ a, (insertionGain L μ (n - 1 - k) v a)^2 ∂letterLaw L μ)

/-- Fixed-count form of the two-factor bound. The last drift is common to
all ranks, while the slopes are summed over the different prefix lengths. -/
def ReverseSquareBound : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ n : ℕ, countVariance L μ n ≤ reverseSquares L μ n ∧
      (L : ℝ) * reverseSquares L μ n ≤
        4 * verticalRate μ * n + excessDrift L μ (n - 1) *
          (4 * n + (5 : ℝ) / 2 * ∑ j ∈ Finset.range n, countSlope L μ j)

/-- When every launch is vertical almost surely, there is no excess drift. -/
def VerticalCountBound : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    interactionMass μ = 0 → ∀ n : ℕ,
      excessDrift L μ n = 0 ∧ countVariance L μ n ≤ 4 * verticalRate μ * n / L

/-- The two estimates for the Poisson count transfer in B5. -/
def CountVarianceUpper : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ n : ℕ, countVariance L μ n ≤ 239440 * (n : ℝ) / L

def CountMeanStep : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ n : ℕ, |expectedHeight L μ (n + 1) - expectedHeight L μ n| ≤ 1380 / (L : ℝ)

structure CountUpperBounds : Prop where
  slope : PointwiseSlopeBound
  drift : ExcessDriftBound
  squares : ReverseSquareBound
  vertical : VerticalCountBound
  variance : CountVarianceUpper
  meanStep : CountMeanStep

/-- B4 consumes G1, B1, the four B2 estimates and just the sum from B3. -/
def CountUpperSupply : Prop :=
  ReverseInsertion → CountVariation → InsertionBounds → SlopeSumBound → CountUpperBounds

end TetrominoDeposition.LineVariance
