/-
Le Chen. Changing the count in a single launch word on a ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.InvariantTarget
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- The cost of changing the launch count. The same estimate works
for any column and the spatial mean, including the empty prefix.
The last assertion allows arbitrary Poisson times, in particular T(L). -/
def WordCost.{u} : Prop :=
  ∃ C : ℝ, 0 < C ∧
    ∀ (α : unitInterval) (L : ℕ) [NeZero L], 3 ≤ L →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (Z : S → Stream L), IID P (letterLaw L (Cell.cellLaw α)) Z →
    ∀ F : Surface L → ℝ, (F = mean ∨ ∃ x : ZMod L, F = fun h => h x) →
      let Y := fun (n : ℕ) (ω : S) => F (height (Z ω) n)
      let f := fun n => ∫ ω, Y n ω ∂P
      (∀ j : ℕ, Integrable (Y j) P ∧
        1 / (L:ℝ) ≤ f (j+1) - f j ∧ f (j+1) - f j ≤ C / (L:ℝ)) ∧
      (∀ (j n : ℕ) (N : S → ℕ), Measurable N → HasLaw N (poissonMeasure n) P →
        IndepFun N Z P →
        let t := (n:ℝ) / L
        let E := fun ω => |Y (j+n) ω - Y (j+N ω) ω|
        Integrable E P ∧ (∫ ω, E ω ∂P) ≤ C * Real.sqrt (t / L)) ∧
      ∀ (t : Time) (N : S → ℕ), Measurable N → HasLaw N (poissonMeasure (L*t)) P →
        MemLp (f ∘ N) 2 P ∧ (t:ℝ) / L ≤ variance (f ∘ N) P ∧
          variance (f ∘ N) P ≤ C^2 * (t:ℝ) / L

end TetrominoDeposition.Ring
