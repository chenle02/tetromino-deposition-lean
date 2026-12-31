/-
Le Chen. Scalar comparison of fixed and Poisson counts. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ComparisonTarget
public import TetrominoDeposition.Ring.CostTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- The same count error for a column or the mean. The scale d
and the two moment bounds enter only for the lower estimate. -/
def ScalarCount.{u} : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (α : unitInterval) (L : ℕ) [NeZero L], 3 ≤ L →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (Z : S → Stream L), IID P (letterLaw L (Cell.cellLaw α)) Z →
    ∀ F : Surface L → ℝ, (F = mean ∨ ∃ x : ZMod L, F = fun h => h x) →
    ∀ (n : ℕ) (N : S → ℕ), Measurable N → HasLaw N (poissonMeasure n) P →
      IndepFun N Z P →
      let t := (n:ℝ) / L
      let Y := fun ω => F (height (Z ω) n)
      let X := fun ω => F (height (Z ω) (N ω))
      let Y₀ := fun ω => Y ω - ∫ ξ, Y ξ ∂P
      let X₀ := fun ω => X ω - ∫ ξ, X ξ ∂P
      MemLp Y 2 P ∧ MemLp X 2 P ∧ Integrable Y P ∧ Integrable X P ∧
      Integrable (fun ω => |Y₀ ω|) P ∧
      Integrable (fun ω => |X₀ ω|) P ∧
      variance Y P ≤ 2 * variance X P ∧
      (∫ ω, |Y₀ ω| ∂P) ≤ Real.sqrt (variance Y P) ∧
      ∀ d k K : ℝ, 0 < d → 0 < k → 0 < K →
        k * d^2 ≤ variance X P → MemLp X₀ 4 P ∧ lpNorm X₀ 4 P ≤ K * d →
        k * Real.sqrt k * d / K^2 - 2 * C * Real.sqrt (t / L) ≤ ∫ ω, |Y₀ ω| ∂P

end TetrominoDeposition.Ring
