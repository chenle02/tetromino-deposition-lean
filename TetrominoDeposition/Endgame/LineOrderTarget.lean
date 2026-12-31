/-
Le Chen. T:tt-order, statement only. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Statement

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

universe u

/-- T:tt-order. For each positive sticky fraction, one pair of constants and
one cutoff work on all marked clock spaces and for every flat solution.
Both the clocks and the flat solution are required to exist. -/
def LineOrder : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    InputsExist.{u} α ∧
    ∃ c C t₀ : ℝ, 0 < c ∧ c ≤ C ∧ 1 ≤ t₀ ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool), MarkedClocks α P N B →
        (∃ H : Ω → ℤ → ℝ≥0 → ℕ, FlatSolution P N B H) ∧
        ∀ H : Ω → ℤ → ℝ≥0 → ℕ, FlatSolution P N B H →
          ∀ t : ℝ, t₀ ≤ t →
            let X := fun ω => (H ω 0 t.toNNReal : ℝ)
            MemLp X 2 P ∧
              c * t ^ (2 / 3 : ℝ) ≤ variance X P ∧
              variance X P ≤ C * t ^ (2 / 3 : ℝ)

end TetrominoDeposition.Endgame
