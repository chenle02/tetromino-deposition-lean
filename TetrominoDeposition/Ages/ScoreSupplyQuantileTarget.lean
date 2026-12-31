/-
Le Chen. Compact-duration upper quantiles at a fixed slope. Book, Chapter 14. Supplies
ScoreInput.lean.
-/
module

public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages

universe v

/-- The upper quantile uses strict exceedance even at atoms. -/
def QuantilesSupply : Prop :=
  ∀ (Ω : Type v) [MeasurableSpace Ω] (X : Diagram Ω) (a c C : ℝ),
    0 < c → 0 < C → X.ScoreBounds a c C → X.Quantiles a

end TetrominoDeposition.Ages
