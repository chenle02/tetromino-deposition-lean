/-
Le Chen. T:power-upper, statement only: the strict chord of the sticky speed, the saving in
the fourth moment of the centred scores and the upper bound for the variance, at every
fraction in [0,1] with one choice of the constants. Book, Chapter 1, with Chapter 14 for the
scores.
-/
module

public import TetrominoDeposition.Mix.OrderTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Mix

universe u

/-- The first two displays at one fraction, E:power-strict and E:power-saving. The function g is
the sticky speed. The scores start from every slope u with |u| ≤ U and are read at site zero. -/
def ScoreSaving (α : unitInterval) (ω U γ C : ℝ) : Prop :=
  ∃ g : ℝ → ℝ, ScoreSpeed.{u} α g ∧ g 1 - g 0 ≤ 1 - ω ∧
    ∀ v : ℝ, |v| ≤ U → ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (G : S → ℝ≥0 → ℝ), IsScore α v P G → ∀ s : ℝ≥0, 1 ≤ s →
        let Y := fun ω => G ω s - s * g v
        MemLp Y 4 P ∧ (eLpNorm Y 4 P).toReal ≤ C * (s : ℝ) ^ (1 / 2 - γ)

/-- The third display at one fraction, E:power-upper, in physical time from the zero profile. -/
def VarianceSaving (α : unitInterval) (γ C : ℝ) : Prop :=
  ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℤ → ℝ≥0 → ℕ) (B : S → ℤ × ℕ → Bool), MarkedClocks α P N B →
    ∀ H, FlatSolution P N B H → ∀ t : ℝ≥0,
      let X := fun ω => (H ω 0 t : ℝ)
      MemLp X 2 P ∧ variance X P ≤ C * (t / (1 + (α : ℝ) * t) ^ (2 * γ))

/-- **T:power-upper, statement only.** One choice of ω, U, γ and C, made before the fraction,
serves the three displays at every fraction in [0,1]. -/
def PowerUpperTarget : Prop :=
  ∃ ω U γ C : ℝ, 0 < ω ∧ ω < 1 ∧ 0 < U ∧ 0 < γ ∧ 0 < C ∧
    ∀ α : unitInterval, ScoreSaving.{u} α ω U γ C ∧ VarianceSaving.{u} α γ C

end TetrominoDeposition.Mix
