/-
Le Chen. The two forms in which the smaller fluctuation power is used. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SpeedInputTarget
public import TetrominoDeposition.Cell.EdgeChordTarget
public import TetrominoDeposition.Cell.IncrementSaveTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe v

/-- The strict chord at the edge gives, at every fixed positive fraction,
the fourth norm at slope zero and the first absolute deviation on a band
of slopes. Both are on the sticky clock. -/
def PowerUsesSupply : Prop :=
  EdgeChord.{v} → ∀ α : unitInterval, 0 < (α : ℝ) →
    ZeroSlopeSaving.{v} α ∧ Ages.SavingBand.{v} α

end TetrominoDeposition.Cell
