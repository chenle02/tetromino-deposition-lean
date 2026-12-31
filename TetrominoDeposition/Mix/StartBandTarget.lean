/-
Le Chen. Statement only: the variance up to the physical time 1/α, with
constants that do not see the fraction. From the two-sided bound of E:exit-band (L:exit-band).
-/
module

public import TetrominoDeposition.Mix.CentredNoise

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

/-- The variance is of order t for α t ≤ 1, for the heights from the zero profile. The two
constants are numbers. Fraction zero is included, and there every t is allowed. -/
def StartBand.{w} : Prop :=
  ∀ (α : unitInterval) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0, (α : ℝ) * t ≤ 1 →
      let X := fun ω => (H ω 0 t : ℝ)
      MemLp X 2 P ∧ (1 - Real.exp (-1)) * t ≤ variance X P ∧
        variance X P ≤ (Real.exp 2 - 1) / 2 * t

end TetrominoDeposition.Mix
