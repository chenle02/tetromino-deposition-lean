/- Le Chen. Assembly, statement. T:tt-order at one positive fraction from inputs proved in
other files: the priced contacts, the recovery at a fixed site, the late replacement, the increment
prices, the two savings, and one exchange table at the scale. Book, Chapter 16. -/
module

public import TetrominoDeposition.Endgame.TtOrderTarget
public import TetrominoDeposition.Cell.IncrementSupplyTarget
public import TetrominoDeposition.Cell.FixedRecoveryTarget
public import TetrominoDeposition.Cell.LateReturnTarget
public import TetrominoDeposition.Cell.IncrementLowerTarget
public import TetrominoDeposition.Cell.IncrementSaveTarget
public import TetrominoDeposition.Cell.PhysicalScaleTarget
public import TetrominoDeposition.Ages.SpeedInputTarget
public import TetrominoDeposition.Gaussian.FlatMixedTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Endgame

open Cell

universe u

/-- The three exchange inputs of `Gaussian.FlatMixedSupply` at the widths W:
one table with the price identity (X02), full mass (X05) and the uniform
exchange, for one choice of ρ, ζ and g. -/
def ExchangeTable (α : unitInterval) (W : ℕ → ℝ) : Prop :=
  ∃ (I : Ordered.Table) (ρ ζ g : ℝ), 0 < ρ ∧ 0 < ζ ∧ 0 < g ∧
    Gaussian.FlatSide.Prices.{u} α W I ρ ζ g ∧ Gaussian.FlatSide.FullMass W I ρ ζ g ∧
    Ordered.UniformExchange W I ρ ζ g

/-- T01, assembly. At a positive fraction, the priced contacts, the recovery at a fixed site, the
late replacement, the increment prices, the saving on a band of slopes and at slope zero, and
an exchange table at the widths of every physical scale of a common velocity, give T:tt-order.
-/
def TtOrder : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    PricedContacts.{u} α → FixedSiteRecovery.{u} α → LateReplacement.{u} α →
    IncrementPrices.{u} α → Ages.SavingBand.{u} α → ZeroSlopeSaving.{u} α →
    (∀ (S : Shells.Variables.Scales) (v : ℝ → ℝ), CommonVelocityOn.{u} α v → S.Physical v →
      ExchangeTable.{u} α (fun n : ℕ => S.W n)) →
    TtOrderAt.{u} α

end TetrominoDeposition.Endgame
