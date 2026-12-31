/-
Le Chen. Two direction choices at one output on the same clocks. T07, Book, Chapter 16.
-/
module

public import TetrominoDeposition.Ring.Join.Target
public import TetrominoDeposition.Endgame.CurvatureTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Endgame

universe u

/-- At integer ages use the same uniform coordinate for both signs.
The terminal site is zero and the scale is the given real scale at those ages. -/
def EndDirectionsSupply : Prop :=
  ∀ (α : unitInterval) (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (D : LocalData Ω) (B : ℝ → ℝ),
    MarkedClocks α P D.N D.A → (∀ n : ℕ, D.B n = B (n : ℝ)) →
    Ring.Join.Directions.{u} α D.v B → EndDirections P D

end TetrominoDeposition.Endgame
