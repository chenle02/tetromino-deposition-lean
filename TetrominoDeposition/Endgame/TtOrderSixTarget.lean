/-
Le Chen. Assembly, corollary, statement. T:tt-order at one positive
fraction from six inputs: the inputs of `TtOrder` without the recovery at a fixed site, which
F10 proves. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TtOrderLeavesTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Endgame

open Cell

universe u

/-- T01, assembly, corollary. At a positive fraction, the priced contacts, the late replacement,
the increment prices, the two savings, and an exchange table at the widths of every physical
scale of a common velocity give T:tt-order at that fraction. -/
def TtOrderSix : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    PricedContacts.{u} α → LateReplacement.{u} α →
    IncrementPrices.{u} α → Ages.SavingBand.{u} α → ZeroSlopeSaving.{u} α →
    (∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), CommonVelocityOn.{u} α v → S.Physical v →
      ExchangeTable.{u} α (fun n : ℕ => S.W n)) →
    TtOrderAt.{u} α

end TetrominoDeposition.Endgame
