/-
Le Chen. A monotone sequence at the mean of an independent Poisson count. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.PoissonBounds
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- Count n can be zero. Independence concerns the entire sequence.
Only the two observed variables need second moments. -/
def CountComparison.{u} : Prop :=
  ∀ (n : ℕ) (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
    (N : S → ℕ), HasLaw N (poissonMeasure n) P →
      1/2 ≤ P.real {ω | n ≤ N ω} ∧ 1/2 ≤ P.real {ω | N ω ≤ n} ∧
      ∀ X : S → ℕ → ℝ, IndepFun N X P → (∀ᵐ ω ∂P, Monotone (X ω)) →
        let Y := fun ω => X ω n
        let Z := fun ω => X ω (N ω)
        MemLp Y 2 P → MemLp Z 2 P →
          (∀ b : ℝ, (∫ ω, (Y ω - b)^2 ∂P) ≤ 2 * ∫ ω, (Z ω - b)^2 ∂P) ∧
          variance Y P + ((∫ ω, Y ω ∂P) - ∫ ω, Z ω ∂P)^2 ≤ 2 * variance Z P

end TetrominoDeposition.Ring
