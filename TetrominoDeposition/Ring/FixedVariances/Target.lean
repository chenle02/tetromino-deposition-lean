/-
Le Chen. Fixed-count variances of a column and the spatial mean. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.PoissonEstimates.Target

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function

namespace TetrominoDeposition.Ring

open Graphical Crossover

attribute [local instance] Lift.wordSpace Lift.wordSingleton

/-- Use the Poisson table at t = n/L. The error tolerance and both
factors are uniform in the width, match, count and experiments. -/
def FixedVariances.{u} : Prop :=
  ∀ (α : unitInterval) (B : ℝ → ℝ) (c C : ℝ), 0 < c → c ≤ C →
    ∃ ε k K : ℝ, 0 < ε ∧ 0 < k ∧ k ≤ K ∧
      ∀ (L : ℕ) [NeZero L], 6 ≤ L →
        let l := (L : ℝ)
        ∀ T : ℝ, 1 ≤ T → 0 < B T → (B T)^2 = l →
        ∀ n : ℕ,
          let t := (n:ℝ) / l
          let W := (B t)^2
          1 ≤ t → 0 < B t →
          (t ≤ T → W ≤ l ∧ Real.sqrt t / W ≤ ε) →
          (T ≤ t → Real.sqrt T / l ≤ ε) →
          ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
            (w : Ω → List (Letter L)), PoissonEstimates.prefixLaw α P w t.toNNReal →
            PoissonEstimates.table P (fun ω => run (w ω) 0) B T t c C →
          ∀ (S : Type u) [MeasurableSpace S] (Q : Measure S) [IsProbabilityMeasure Q]
            (Z : S → Stream L), IID Q (letterLaw L (Cell.cellLaw α)) Z →
            let H := fun ξ => height (Z ξ) n
            let V := variance (fun ξ => H ξ 0) Q
            let U := variance (mean ∘ H) Q
            Statistics Q H ∧
              (t ≤ T → bounds k K V W ∧ bounds k K U (W^2/l)) ∧
              (T ≤ t → bounds k K V (l*t/T) ∧ bounds k K U (l*t/T))

end TetrominoDeposition.Ring
