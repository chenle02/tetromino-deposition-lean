/-
Le Chen. From the response bounds to the flat line variance. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Endgame.DyadicTarget
public import TetrominoDeposition.Ring.Crossover.Line

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter

namespace TetrominoDeposition.Endgame

open Graphical

universe u

/-- At a fixed fraction one pair of constants and one real cutoff work
for every marked realization and every flat solution on it. -/
def CommonFlatOrder (α : unitInterval) : Prop :=
  ∃ c C s : ℝ, 0 < c ∧ c ≤ C ∧ 1 ≤ s ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Cell.Bits), MarkedClocks α P N M →
      ∀ H : Ω → ℤ → Time → ℕ, FlatSolution P N M H →
        ∀ t : ℝ, s ≤ t →
          let Y := fun ω => (H ω 0 t.toNNReal : ℝ)
          MemLp Y 2 P ∧ Ring.Crossover.bounds c C (variance Y P) (t ^ (2/3 : ℝ))

/-- The two response estimates have the same R and the same scale.
The second conclusion is the ttOrder input of Ring.crossover_of at α. -/
def FlatOrderSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ) (R : ℕ → ℝ), S.Physical v →
      Cell.DirectionBounds.{u} α v S.B → Cell.TwoProfileBounds.{u} α S.B →
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        c * S.B (n : ℝ) ^ 3 ≤ R n ∧ R n ≤ C * S.B (n : ℝ) ^ 3) →
      (∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ᶠ n : ℕ in atTop,
        |R (2 * n) - 2 * R n| ≤ C * (n : ℝ) ^ (-δ) * S.B (n : ℝ) ^ 3) →
      CommonFlatOrder.{u} α ∧ Ring.Crossover.FlatOrder.{u} α

end TetrominoDeposition.Endgame
