/-
Le Chen. Statement only: a Poisson count exceeds its mean by a given
amount with a probability bounded below. Book, Chapter 13 (E:power-poisson and the first case
of L:power-counts) and Chapter 19.
-/
module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

@[expose] public section
noncomputable section

open ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

/-- E:power-poisson: the count lies between μ + z and μ + 3z. -/
def PoissonWindow : Prop :=
  ∀ (μ : ℝ≥0) (z : ℝ), 0 < μ → 0 < z → ((μ : ℝ) + 2 * z) / z ^ 2 ≤ 1 / 2 →
    1 / 2 * Real.exp (-(3 * z * Real.log (1 + 2 * z / μ))) ≤
      (poissonMeasure μ).real {n : ℕ | (μ : ℝ) + z ≤ n ∧ (n : ℝ) ≤ μ + 3 * z}

/-- The use in L:mix-n-g02. At the sticky fraction a ≤ 1/2 the S count of a sticky time v has mean
v (1-a)/a. During v in [κ/4, κ/2] its excess is worth between 6 and 18 sticky units of √a, with a
probability that depends on κ only. -/
def PoissonExcess : Prop :=
  ∀ κ : ℝ, 0 < κ → κ < 1 / 4 → ∀ a : ℝ, 0 < a → a ≤ 1 / 2 →
    ∀ μ : ℝ≥0, κ / 4 * ((1 - a) / a) ≤ μ → (μ : ℝ) ≤ κ / 2 * ((1 - a) / a) →
      1 / 2 * Real.exp (-(1728 / κ)) ≤
        (poissonMeasure μ).real {n : ℕ | 6 ≤ √a * (n - μ) ∧ √a * (n - μ) ≤ 18}

end TetrominoDeposition.Mix
