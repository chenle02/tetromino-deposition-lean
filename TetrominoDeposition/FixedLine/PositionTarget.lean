/-
Le Chen. T:position, statement only: at a fixed positive sticky fraction, the variance of the
flat height on the line is at least a power of time with an exponent greater than 1/2. Book,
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

/-- **T:position, statement only.** Fix 0 < α ≤ 1. The clocks and marks exist, and every choice
of them carries the flat heights. There are c > 0, η > 0 and t₀ > 0, chosen after α and before
the clocks, such that the variance of H_t(0) is at least c t^(1/2 + η) for all real t ≥ t₀.
As in the book, no value of η is part of the statement. -/
def PositionTarget : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    InputsExist.{u} α ∧
    (∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
      ∃ H, FlatSolution P N B H) ∧
    ∃ c η t₀ : ℝ, 0 < c ∧ 0 < η ∧ 0 < t₀ ∧
      ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
        (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
        ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0, t₀ ≤ t →
          let X := fun ω => (H ω 0 t : ℝ)
          MemLp X 2 P ∧ c * (t : ℝ) ^ (1 / 2 + η) ≤ variance X P

end TetrominoDeposition.FixedLine
