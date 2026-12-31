/-
Le Chen. B3 for T:line-variance, statement only. Fixed-count exponential and mean slope bounds
from Chapters 8 and 12.
-/
module

public import TetrominoDeposition.LineVariance.InsertionBoundsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- The catalogue bounds at a covering anchor. Rows are numbered from zero.
The last inequality is the uniform cost used for interacting letters. -/
def CatalogueCost : Prop :=
  ∀ g : Mark,
    let w := Landing.width g
    1 ≤ w ∧ w ≤ 4 ∧ (footprint g).card = w ∧ (readers g).card ≤ w + 2 ∧
    (∀ j ∈ footprint g, 1 + (rows g j).sup id ≤ 5 - w) ∧
    ((w : ℝ) + 2) * Real.exp ((5 - (w : ℝ)) / 4) - 1 ≤ 15 / 2

/-- One more IID letter from flat. Both moments are uncentred and use
the same output site. The anchor is uniform on the L sites. -/
def CountExpStep : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ θ : ℝ, |θ| = Real.sqrt (interactionMass μ) / 4 →
    ∀ (n : ℕ) (x : ZMod L),
      laplace L μ θ (fun h => h x) (n + 1) ≤
        (1 + (θ * verticalRate μ + interactionMass μ + 15 * interactionWidth μ / 2) / L) *
          laplace L μ θ (fun h => h x) n

/-- The two signs in E:vertical-exponential at count time n/L, with the interacting cost of
Chapter 12. -/
def CountCenteredExp : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ θ : ℝ, |θ| = Real.sqrt (interactionMass μ) / 4 →
    ∀ (n : ℕ) (x : ZMod L),
      let t := (n : ℝ) / L
      laplace L μ θ (fun h => h x - verticalRate μ * t) n ≤
        Real.exp ((interactionMass μ + 15 * interactionWidth μ / 2) * t)

/-- Both upper bounds of Chapter 12 for the mean at the origin. -/
def CountMeanBound : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    0 < interactionMass μ → ∀ n : ℕ,
      let p := interactionMass μ
      let W := interactionWidth μ
      let t := (n : ℝ) / L
      let b := (p + 15 * W / 2) * t / (Real.sqrt p / 4)
      expectedHeight L μ n - verticalRate μ * t ≤ b ∧ b ≤ 34 * W * t / Real.sqrt p

/-- The initial n slopes in the form used by B4, including the empty sum. -/
def SlopeSumBound : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    0 < interactionMass μ → ∀ n : ℕ,
      (∑ j ∈ Finset.range n, countSlope L μ j) ≤ 68 * (n : ℝ) / Real.sqrt (interactionMass μ)

/-- B3. Only the final clause takes the drift bounds of B2 as an input. -/
structure MeanSlopeBounds : Prop where
  catalogue : CatalogueCost
  step : CountExpStep
  centered : CountCenteredExp
  mean : CountMeanBound
  slope (drift : DriftBounds) : SlopeSumBound

end TetrominoDeposition.LineVariance
