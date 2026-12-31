/-
Le Chen. The gain summed over all prices without a logarithm, at a fixed positive fraction:
the producer of `IncrementPrices`. Book, Chapter 15 (L:fixed-prices, E:fixed-priced, whose
case p = 0 is P:fixed-contact). Statement only.
-/
module

public import TetrominoDeposition.Cell.IncrementLowerTarget
public import TetrominoDeposition.Cell.IncrementSupplyTarget
public import TetrominoDeposition.Ages.AgeTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe u

/-- The slope bounds used in Chapter 15: E:power-physical-upper and P:power-secants (Chapter 14),
in physical units on the band of width a. The constants come before the clock space. -/
def PriceSlopes (α : unitInterval) : Prop :=
  ∃ a γ C p c : ℝ, 0 < a ∧ 0 < γ ∧ 0 < C ∧ 1 ≤ p ∧ 0 < c ∧
    Ages.AtFraction.{u} α fun X => X.PhysicalBounds a γ C ∧ X.Secants p c

/-- The wait count, Chapter 15. At a tie, two launches of the extra clock after the change of
colour gain one, unless an ordinary launch comes first. The time spent near a tie bounds the
cost of such short waits. -/
def PricesFromContacts : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    PriceSlopes.{u} α → PricedContacts.{u} α → IncrementPrices.{u} α

/-- The time near a tie, with the price weights: Chapter 15. -/
def ContactSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → PriceSlopes.{u} α → PricedContacts.{u} α

/-- The producer. Its only hypothesis is the pair of slope bounds. -/
def IncrementPricesSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) → PriceSlopes.{u} α → IncrementPrices.{u} α

end TetrominoDeposition.Cell
