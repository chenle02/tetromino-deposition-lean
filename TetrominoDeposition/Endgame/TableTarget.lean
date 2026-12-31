/-
Le Chen. Assembly of the exchange table, statement. The table that T:tt-order takes, at the
widths of every physical scale of a common velocity, from the price identity (X02), the
prescribed lines (X09) and the realization at the radii (X11). Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.TtOrderLeavesTarget
public import TetrominoDeposition.Exchange.PriceIdentityTarget
public import TetrominoDeposition.Exchange.RadiiTarget
public import TetrominoDeposition.Shells.LinesTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Endgame

open Cell

/-- The exchange table at every positive fraction where the two savings hold. The premises on
α and the premise on S and v are those of `TtOrderThree`, so the conclusion is its third
input. All clock spaces are in `Type`, the universe of the clocks in X11. -/
def TableAt : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    Ages.SavingBand.{0} α → ZeroSlopeSaving.{0} α →
    ∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), CommonVelocityOn.{0} α v → S.Physical v →
      ExchangeTable.{0} α (fun n : ℕ => S.W n)

/-- The assembly. The three premises are proved in other files. -/
def TableSupply : Prop :=
  Exchange.PriceIdentitySupply.{0} → Shells.Lines.LinesSupply.{0} → Exchange.RadiiSupply →
    TableAt

end TetrominoDeposition.Endgame
