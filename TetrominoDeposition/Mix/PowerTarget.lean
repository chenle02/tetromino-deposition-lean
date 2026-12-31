/-
Le Chen. Statements B to E, statement only: the uniform strict chord, the
fourth moment, the upper bound of the variance and its lower bound with a logarithmic loss.
Book, Chapter 1 (T:power-upper) with its proof in Chapter 14, and C:power-log, Chapter 14. The
first two are for positive fractions only.
-/
module

public import TetrominoDeposition.Statement
public import TetrominoDeposition.Ages.ScoreInput

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

open Ages

/-- **Unit F4, statement B.** E:power-strict for 0 < α ≤ 1. X.speed is the sticky speed g. The
Brownian endpoint α = 0 is not included. -/
def UniformStrict.{v} : Prop :=
  ∃ ω : ℝ, 0 < ω ∧ ω < 1 ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S), X.speed 1 - X.speed 0 ≤ 1 - ω

/-- **Unit F4, statement C.** E:power-saving for 0 < α ≤ 1, at every site y. The book prints
site zero. The band, the power and the constant are chosen before the fraction. The Brownian
endpoint α = 0 is not included. -/
def UniformSaving.{v} : Prop :=
  ∃ U γ C : ℝ, 0 < U ∧ 0 < γ ∧ γ < 1/2 ∧ 0 < C ∧
    ∀ (S : Type v) [MeasurableSpace S] (X : Diagram S) (s : ℝ), 1 ≤ s →
      ∀ u : ℝ, |u| ≤ U → ∀ y : ℤ,
        let F := fun ω => X.score 0 s u y ω - s * X.speed u
        MemLp F 4 X.law ∧ (eLpNorm F 4 X.law).toReal ≤ C * s ^ (1/2 - γ : ℝ)

/-- **Unit F4, statement D.** E:power-upper, in physical time, at every fraction 0 ≤ α ≤ 1 and
every time. This is the third display of T:power-upper, not the whole theorem. The form is that
of the upper bound in `OriginBounds`. -/
def PowerUpper.{w} : Prop :=
  ∃ C γ : ℝ, 0 < C ∧ 0 < γ ∧
    ∀ (α : unitInterval) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool), MarkedClocks α P N B →
      ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0,
        let X := fun ω => (H ω 0 t : ℝ)
        MemLp X 2 P ∧ variance X P ≤ C * t / (1 + (α : ℝ) * t) ^ (2 * γ)

/-- **Unit F4, statement E.** E:power-log of C:power-log, in physical time, at every fraction
0 ≤ α ≤ 1 and every time. The second sentence of the corollary, on the Brownian process, is not
included. -/
def LogLower.{w} : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (α : unitInterval) (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → ℤ → ℝ≥0 → ℕ) (B : Ω → ℤ × ℕ → Bool), MarkedClocks α P N B →
      ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0,
        let X := fun ω => (H ω 0 t : ℝ)
        let L := Real.log (2 + (α : ℝ) * t)
        MemLp X 2 P ∧ c * (t / √(1 + (α : ℝ) * t)) * (α / L + 1 / L ^ 4) ≤ variance X P

end TetrominoDeposition.Mix
