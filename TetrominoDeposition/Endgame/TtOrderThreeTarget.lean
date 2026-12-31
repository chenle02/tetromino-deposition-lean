/-
Le Chen. Reduced statement. T:tt-order at one positive fraction from three
inputs: the two savings and one exchange table at the scale. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TtOrderLeavesTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Endgame

open Cell

universe u

/-- T01, reduced. At a positive fraction, the saving on a band of slopes, the saving at slope
zero, and an exchange table at the widths of every physical scale of a common velocity give
T:tt-order at that fraction. -/
def TtOrderThree : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    Ages.SavingBand.{u} α → ZeroSlopeSaving.{u} α →
    (∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), CommonVelocityOn.{u} α v → S.Physical v →
      ExchangeTable.{u} α (fun n : ℕ => S.W n)) →
    TtOrderAt.{u} α

end TetrominoDeposition.Endgame
