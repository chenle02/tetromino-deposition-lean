/-
Le Chen. G1 for T:line-variance. Insertion in a finite IID word, revealing letters from the
end. Fixed-count counterpart of Chapter 12. Statement only.
-/
module

public import TetrominoDeposition.Ring.WordAverage
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- Variance of the height at zero after exactly n IID launches from flat. -/
def countVariance (L : ℕ) [NeZero L] (μ : Measure Mark) (n : ℕ) : ℝ :=
  variance (fun w : Fin n → Letter L => run (List.ofFn w) 0 0) (wordLaw L μ n)

/-- Insert a before the fixed chronological suffix v. Only the j earlier
letters are averaged, with the same prefix in both runs. -/
def insertionGain (L : ℕ) [NeZero L] (μ : Measure Mark) (j : ℕ)
    (v : List (Letter L)) (a : Letter L) : ℝ :=
  avg L μ j (fun u => run (u ++ (a :: v)) 0 0 - run (u ++ v) 0 0)

/-- At every rank the mean gain is the first difference of expected height.
Revealing the last k letters first, the next variance contribution is the
variance over the inserted letter with those k letters held fixed. -/
def ReverseInsertion : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L →
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ],
      (∀ j k : ℕ,
        avg L μ k (fun v => ∫ a, insertionGain L μ j v a ∂letterLaw L μ) =
          expectedHeight L μ (j + k + 1) - expectedHeight L μ (j + k)) ∧
      ∀ n : ℕ, countVariance L μ n =
        ∑ k ∈ Finset.range n, avg L μ k (fun v =>
          variance (insertionGain L μ (n - 1 - k) v) (letterLaw L μ))

end TetrominoDeposition.LineVariance
