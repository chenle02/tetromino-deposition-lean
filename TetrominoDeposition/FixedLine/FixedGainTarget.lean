/-
Le Chen. T:fixed-gain, statement only: at a fixed positive sticky fraction, lower bounds for
the mean absolute deviation and the variance of the flat height on the line. Book,
Chapter 1.
-/
module

public import TetrominoDeposition.Statement

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.FixedLine

universe u

/-- **T:fixed-gain, statement only.** Fix 0 < α ≤ 1. The clocks and marks exist, and every
choice of them carries the flat heights. There are c > 0 and t₀, chosen after α and before the
clocks, such that for all real t ≥ t₀ the mean absolute deviation of H_t(0) is at least
c t^(1/4) and its variance is at least c² √t, with the same c. -/
def FixedGainTarget : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    InputsExist.{u} α ∧
    (∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
      ∃ H, FlatSolution P N B H) ∧
    ∃ c t₀ : ℝ, 0 < c ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
        ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0, t₀ ≤ t →
          let X := fun ω => (H ω 0 t : ℝ)
          MemLp X 2 P ∧
          c * (t : ℝ) ^ (1 / 4 : ℝ) ≤ ∫ ω, |X ω - ∫ w, X w ∂P| ∂P ∧
          c ^ 2 * √(t : ℝ) ≤ variance X P

end TetrominoDeposition.FixedLine
