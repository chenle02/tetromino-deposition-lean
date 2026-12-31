/-
Le Chen. Variance rates at the matching scale. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ScaleEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

open Graphical Crossover

/-- Row 7B of T:rc-scales. Use the Poisson limits and the late table
on one test experiment. The rate per launch is the supplied σ₂.
The tolerance for √T/L and both factors precede the width and match. -/
def MatchingRates.{u} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (B : ℝ → ℝ) (c C : ℝ), 0 < c → c ≤ C →
      ∃ ε k K : ℝ, 0 < ε ∧ 0 < k ∧ k ≤ K ∧
        ∀ (L : ℕ) [NeZero L], 6 ≤ L →
          let μ := Cell.cellLaw α
          let l := (L : ℝ)
          let γ := launchSpeed L μ
          ∀ T σ₂ : ℝ, 1 ≤ T → (B T)^2 = l → Real.sqrt T / l ≤ ε →
            ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
              (Z : Ω → Stream L), IID P (letterLaw L μ) Z →
            ∀ J : Time → Ω → ℕ,
              (∀ t, Measurable (J t) ∧ IndepFun (J t) Z P ∧
                HasLaw (J t) (poissonMeasure (L*t)) P) →
              let H := fun (t : Time) (ω : Ω) => height (Z ω) (J t ω)
              limits P H (fun t => (t:ℝ)) (l * (σ₂ + γ^2)) →
              (∀ t : Time, T ≤ (t:ℝ) → ScaleTable P (H t) B T t c C) →
              bounds k K (l * (σ₂ + γ^2)) (l / T) ∧ bounds k K σ₂ (1 / T)

end TetrominoDeposition.Ring
