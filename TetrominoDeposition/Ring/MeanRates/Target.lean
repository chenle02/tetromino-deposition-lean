/-
Le Chen. Limiting variance rates of the spatial mean at fixed width. Book, Chapter 17 (units)
and through E:ring-variance.
-/
module

public import TetrominoDeposition.Ring.ClockRateTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical

/-- One cell on a fixed ring, started flat. The column and the spatial
mean share the same σ₂ per launch and L (σ₂ + γ²) per unit of Poisson
time. Only independence of each count from the full word is required. -/
def MeanRates.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (L : ℕ) [NeZero L], 3 ≤ L →
      let μ := Cell.cellLaw α
      let γ := launchSpeed L μ
      ∃ σ₂ C : ℝ, 0 ≤ σ₂ ∧ 0 ≤ C ∧
        ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
          (Z : S → Stream L), IID P (letterLaw L μ) Z →
          let Y := fun (n : ℕ) (ω : S) => mean (height (Z ω) n)
          CountRate P Z γ σ₂ C ∧
          (∀ n, MemLp (Y n) 2 P) ∧
          Tendsto (fun n : ℕ => variance (Y n) P / (n : ℝ)) atTop (𝓝 σ₂) ∧
          ∀ N : Time → S → ℕ, (∀ t, Measurable (N t) ∧ IndepFun (N t) Z P ∧
            HasLaw (N t) (poissonMeasure (L*t)) P) →
            let U := fun (t : Time) (ω : S) => Y (N t ω) ω
            ClockRates P Z N γ σ₂ ∧
            (∀ t, MemLp (U t) 2 P) ∧
            Tendsto (fun t : Time => variance (U t) P / (t : ℝ)) atTop
              (𝓝 ((L : ℝ) * (σ₂ + γ^2)))

end TetrominoDeposition.Ring
