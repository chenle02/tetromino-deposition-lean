/-
Le Chen. T:fixed-comparison, statement only: the deviation and the variance of the flat height
against the scale B of the speed, the ratios of B, and the order t^(2/3) read from the speed.
Book, Chapter 1, also for B and the conventions.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Cell

open Graphical Shells.Variables

universe u

/-- **T:fixed-comparison, statement only.** Fix 0 < α ≤ 1. Here v is the speed on the line, the
same on every marked space, and B(t) is the one positive solution b of t κ(1/b) = b for t > 0, with
κ x = v x - v 0. The three clauses on v and B are those of T:rc-scales. The constants come before
the space, and one c serves E:fixed-comparison and E:fixed-ratios. The last clause is the sentence
on the order t^(2/3), for the variance of each flat solution. -/
def FixedComparison : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∃ v B : ℝ → ℝ, CommonVelocityOn.{u} α v ∧
      (∀ t : ℝ, 0 < t → 0 < B t ∧ t * kappa v (1 / B t) = B t) ∧
      (∀ t b : ℝ, 0 < t → 0 < b → t * kappa v (1 / b) = b → b = B t) ∧
      ∃ a₀ c C t₀ : ℝ, 0 < a₀ ∧ 0 < c ∧ 0 < C ∧ 0 < t₀ ∧
        (∀ r t : ℝ, t₀ ≤ r → r ≤ t →
          c * (t / r) ^ a₀ ≤ B t / B r ∧ B t / B r ≤ √(t / r)) ∧
        ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
          (N : S → Counts) (M : S → Bits), MarkedClocks α P N M →
          ∀ H : S → ℤ → ℝ≥0 → ℕ, FlatSolution P N M H →
            let X := fun (t : ℝ≥0) (ω : S) => (H ω 0 t : ℝ)
            let V := fun t : ℝ≥0 => variance (X t) P
            (∀ t : ℝ≥0, t₀ ≤ (t : ℝ) →
              let D := ∫ ω, |X t ω - ∫ w, X t w ∂P| ∂P
              MemLp (X t) 2 P ∧ c * B t ≤ D ∧ D ≤ √(V t) ∧ √(V t) ≤ C * B t) ∧
            ((∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ t : ℝ≥0 in atTop,
                k * (t : ℝ) ^ (2 / 3 : ℝ) ≤ V t ∧ V t ≤ K * (t : ℝ) ^ (2 / 3 : ℝ)) ↔
              ∃ k K : ℝ, 0 < k ∧ 0 < K ∧ ∀ᶠ x : ℝ in 𝓝[>] 0,
                k * x ^ 2 ≤ kappa v x ∧ kappa v x ≤ K * x ^ 2)

end TetrominoDeposition.Cell
