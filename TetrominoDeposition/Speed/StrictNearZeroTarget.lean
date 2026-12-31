/-
Le Chen. Affine rays and strict convexity of the speed near zero (P:power-strict) at one fixed
positive fraction, in the sticky units of `Ages.Diagram`. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.EdgeChordTarget
public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Speed

open Ages

/-- Every nontrivial interval on which g is affine lies in a ray on which g
is given by the same line. -/
def AffineRays (g : ℝ → ℝ) : Prop :=
  ∀ eL eR m c : ℝ, eL < eR → (∀ x ∈ Icc eL eR, g x = m * x + c) →
    (∀ x, eL ≤ x → g x = m * x + c) ∨ (∀ x, x ≤ eR → g x = m * x + c)

/-- P:power-strict at one fixed positive fraction. The affine rays hold for
every realization. Given the strict edge chord, a radius and, for each step,
a curvature margin are chosen before the clocks; uniformity in the fraction
is not claimed. `X.curvature u h` is half the book's second difference. -/
def StrictNearZero.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    AtFraction.{v} α (fun X => AffineRays X.speed) ∧
    (Cell.EdgeChord.{v} →
      ∃ a : ℝ, 0 < a ∧
        AtFraction.{v} α (fun X => StrictConvexOn ℝ (Icc (-a) a) X.speed) ∧
        ∀ h : ℝ, 0 < h → h ≤ a → ∃ c : ℝ, 0 < c ∧
          AtFraction.{v} α (fun X => ∀ u : ℝ, |u| ≤ a - h → c ≤ X.curvature u h))

end TetrominoDeposition.Speed
