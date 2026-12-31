/-
Le Chen. The time near a tie and the prices of the increments from the slope bounds and
the power inputs. Book, Chapter 15. Statement only.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesTarget
public import TetrominoDeposition.Cell.PowerReturnTarget
public import TetrominoDeposition.Cell.PowerConnectionTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

open Rate

universe u

/-- The hypotheses are those of `fixedSiteRecovery` (F10) without `LocalCover`.
One rate `I` satisfies all four conditions on it. -/
def PricesFromPower : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    PriceSlopes.{u} α → PowerSegment.{u} α → PowerConnection.{u} α →
    ∀ I : ℝ → ℝ, RateBasics.{u} α I →
      (∃ σ c C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < c ∧ 0 < C ∧ PowerBounds I σ c C) →
      Doubling I → PowerReturn.{u} α I →
      PricedContacts.{u} α ∧ IncrementPrices.{u} α

end TetrominoDeposition.Cell
