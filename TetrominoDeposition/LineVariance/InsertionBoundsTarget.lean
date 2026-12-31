/-
Le Chen. B2 for T:line-variance, statement only. Fixed-count forms of the gain and drift
bounds in Chapter 12.
We adapt the comparison of growth with gaps between neighbouring columns in S. Chatterjee,
Existence of stationary ballistic deposition on the infinite lattice (2023).
-/
module

public import TetrominoDeposition.LineVariance.ReverseInsertionTarget
public import TetrominoDeposition.LineVariance.VariationTarget
public import TetrominoDeposition.Ring.SpreadTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped Classical

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- ν in Chapter 8. A supported upright bar adds four, a supported cell one. -/
def verticalRate (μ : Measure Mark) : ℝ :=
  ∫ g, if Cell.interacting g then 0 else ((piece g.1).card : ℝ) ∂μ

/-- W in Chapter 12. Noninteracting marks contribute zero width. -/
def interactionWidth (μ : Measure Mark) : ℝ :=
  ∫ g, if Cell.interacting g then (Landing.width g : ℝ) else 0 ∂μ

/-- The noninteracting part of G1's gain, before integrating the current letter. -/
def verticalGain (L : ℕ) [NeZero L] (μ : Measure Mark) (j : ℕ)
    (v : List (Letter L)) (a : Letter L) : ℝ :=
  if Cell.interacting a.2 then 0 else insertionGain L μ j v a

/-- uⱼ in the fixed-count route. Scale the one-letter mean increment by L
before subtracting the per-site vertical rate. -/
def excessDrift (L : ℕ) [NeZero L] (μ : Measure Mark) (j : ℕ) : ℝ :=
  (L : ℝ) * (expectedHeight L μ (j + 1) - expectedHeight L μ j) - verticalRate μ

/-- Bounds on p, ν and W for every joint mark law, including p = 0. -/
def JarBounds : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    0 ≤ interactionMass μ ∧ interactionMass μ ≤ 1 ∧
    0 ≤ verticalRate μ ∧ verticalRate μ ≤ 4 ∧
    interactionMass μ ≤ interactionWidth μ ∧ interactionWidth μ ≤ 4 * interactionMass μ

/-- Hold the suffix and current letter fixed. Only the j-letter prefix is
averaged. Each case gives the uniform bound for B4 and the mark-specific bound. -/
def GainBounds : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ (j : ℕ) (v : List (Letter L)) (a : Letter L),
      let d := insertionGain L μ j v a
      let σ := countSlope L μ j
      0 ≤ d ∧
      (¬ Cell.interacting a.2 → d ≤ 4 ∧ d ≤ ((piece a.2.1).card : ℝ)) ∧
      (Cell.interacting a.2 → d ≤ 4 + 5 * σ / 2 ∧
        d ≤ 4 + ((Landing.width a.2 : ℝ) + 1) * σ / 2)

/-- The lower bound holds separately at every suffix. The integral uses the
full letter law, with zero integrand at interacting marks. -/
def VerticalContribution : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ (j : ℕ) (v : List (Letter L)),
      verticalRate μ ≤ (L : ℝ) * ∫ a, verticalGain L μ j v a ∂letterLaw L μ

/-- The two bounds of Chapter 12 at the last insertion rank. Both use the slope at count j, before
the new letter. -/
def DriftBounds : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L → ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
    ∀ j : ℕ, interactionWidth μ * countSlope L μ j / 2 ≤ excessDrift L μ j ∧
      excessDrift L μ j ≤ interactionWidth μ * (4 + 5 * countSlope L μ j / 2)

/-- B2. The four clauses can also be used as separate hypotheses in B3 and B4. -/
structure InsertionBounds : Prop where
  jar : JarBounds
  gain : GainBounds
  vertical : VerticalContribution
  drift : DriftBounds

end TetrominoDeposition.LineVariance
