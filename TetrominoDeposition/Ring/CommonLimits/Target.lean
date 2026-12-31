/-
Le Chen. Common limiting variance rates at fixed width. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Crossover.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

/-- A test experiment exists. One nonnegative rate works for every
experiment at this width, including streams with no clock specified. -/
def CommonLimits.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      let μ := Cell.cellLaw α
      let γ := launchSpeed L μ
      ∃ σ₂ : ℝ, 0 ≤ σ₂ ∧
        (∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S), IsProbabilityMeasure P ∧
          ∃ (Z : S → Stream L) (N : Time → S → ℕ), IID P (letterLaw L μ) Z ∧
            ∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧ HasLaw (N t) (poissonMeasure (L*t)) P) ∧
        ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
          (Z : S → Stream L), IID P (letterLaw L μ) Z →
          let F := fun (n : ℕ) (ω : S) => height (Z ω) n
          (∀ n, MemLp (fun ω => F n ω 0) 2 P ∧ MemLp (mean ∘ F n) 2 P) ∧
          Crossover.limits P F (fun n => (n:ℝ)) σ₂ ∧
          ∀ N : Time → S → ℕ,
            (∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧ HasLaw (N t) (poissonMeasure (L*t)) P) →
            let H := fun (t : Time) (ω : S) => F (N t ω) ω
            (∀ t, MemLp (fun ω => H t ω 0) 2 P ∧ MemLp (mean ∘ H t) 2 P) ∧
            Crossover.limits P H (fun t => (t:ℝ)) ((L:ℝ) * (σ₂ + γ^2))

end TetrominoDeposition.Ring
