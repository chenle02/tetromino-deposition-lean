/-
Le Chen. Curvature on the reference clocks, with the two directions from the line. T03, Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.EndDirectionsTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Endgame

open Cell

/-- One marked clock space, one physical scale at integer ages and one
independent Gaussian walk law for the response and every covariance. -/
def CurvatureSupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (ν : Gaussian.Law) [IsProbabilityMeasure ν] (d : ℝ≥0), 0 < d → Gaussian.Walk ν d →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (D : LocalData Ω) (B : ℝ → ℝ), MarkedClocks α P D.N D.A →
      D.v = velocity P D.N (marks ∘ D.A) 0 →
      Scales D → (∀ n : ℕ, D.B n = B (n : ℝ)) →
      Ring.Join.Directions.{u} α D.v B → LocalBounds P D ν →
      CurvatureBounds P D ν d

end TetrominoDeposition.Endgame
