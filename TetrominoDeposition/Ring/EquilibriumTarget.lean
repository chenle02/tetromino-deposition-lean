/-
Le Chen. The equilibrium width and its fixed-count lower bound. Book, Chapters 6 and 7.
-/
module

public import TetrominoDeposition.Ring.RelaxationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- The long-count case of the fixed-count lower bound, for every jar.
This is the range of counts used at equilibrium. -/
def LongCountLower.{u} : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (Z : S → Stream L), IID P (letterLaw L μ) Z → ∀ n : ℕ, L^2 ≤ n →
        Real.log (1+(L:ℝ)) / 32768 ≤ ∫ ω, widthSq (height (Z ω) n) ∂P

/-- Full chain of estimates for the unique stationary law from InvariantProfile. -/
def EquilibriumWidth : Prop :=
  ∀ (L : ℕ) [NeZero L] (μ : Measure Mark) [IsProbabilityMeasure μ], Admissible L μ →
    0 < interactionMass μ → ∀ π : Measure (Surface L), Stationary μ π →
      Real.log (1+(L:ℝ)) / 32768 ≤ saturated π ∧
        saturated π ≤ (∫ h, halfRange h ^ 2 ∂π) ∧
        (∫ h, halfRange h ^ 2 ∂π) ≤ rangeBound L μ ∧
        Integrable widthSq π ∧ Integrable (fun h => halfRange h ^ 2) π

end TetrominoDeposition.Ring
