/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
-/
module

public import TetrominoDeposition.Cell.GeneratorTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Uniform upper bound for an expected one-launch gain at |u| ≤ U. -/
def gainBound (α : unitInterval) (U : ℝ) := 1 + 2 * (bondCost α + U)

/-- Line, one cell and physical time. The first inequality changes the
duration. The other two concern deviations about the incoming mean. -/
def ScoreConcentration.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → ∀ U : ℝ, 0 ≤ U →
    let D := gainBound α U
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
    ∀ u : ℝ, |u| ≤ U → ∀ (z : ℤ) (t : Time),
      let X := fun s => scoreFromZero N (marks ∘ B) .output u z s
      let m := fun s => ∫ ω, X s ω ∂P
      let Y := fun ω => X t ω - m t
      (∀ θ : ℝ, |θ| ≤ 1 / (2 * D) →
        let a := 1 + D * θ
        0 < a ∧ (∫ ω, Real.exp (θ * X t ω) ∂P) ≤ Real.exp (θ * m (a.toNNReal * t)) ∧
        Integrable (fun ω => Real.exp (θ * Y ω)) P ∧
        (∫ ω, Real.exp (θ * Y ω) ∂P) ≤ Real.exp (D^2 * θ^2 * (t:ℝ))) ∧
      ∀ r : ℝ, 0 ≤ r →
        P.real {ω | r ≤ |Y ω|} ≤
          2 * Real.exp (-(min (r^2 / (1 + (t:ℝ))) r) / (4 * D^2))

end TetrominoDeposition.Cell
