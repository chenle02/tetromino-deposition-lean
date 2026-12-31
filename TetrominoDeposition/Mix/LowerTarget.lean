/-
Le Chen. The lower half of T:single-variance, with one constant for every
fraction. Book, T:uniform-lower. Statements only.
-/
module

public import TetrominoDeposition.Mix.PowerTarget
public import TetrominoDeposition.Mix.SetGainTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

open Ages (Diagram)

/-- E:uniform-first for 0 < α ≤ 1. The first absolute moment of the score at slope zero is at least
of order s^(1/4). The constant and the first age are chosen before the fraction. The Brownian
endpoint α = 0 is not included. -/
def UniformFirst.{v} : Prop :=
  ∃ c s₀ : ℝ, 0 < c ∧ 1 ≤ s₀ ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ), s₀ ≤ s →
      c * s ^ ((1:ℝ)/4) ≤ X.fluct s 0

/-- The lower bound of T:uniform-lower in physical time, at every fraction 0 ≤ α ≤ 1 and every
time. The form is that of the lower bound in `OriginBounds`. -/
def PowerLower.{w} : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (α : unitInterval) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool), MarkedClocks α P N B →
      ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0,
        let X := fun ω => (H ω 0 t : ℝ)
        MemLp X 2 P ∧ c * t / √(1 + (α : ℝ) * t) ≤ variance X P

/-- The unit L1: the lower half from the gain for sets of prices (B5). -/
def LowerSupply.{v} : Prop := UniformSetGain.{v} → UniformFirst.{v} ∧ PowerLower.{v}

end TetrominoDeposition.Mix
