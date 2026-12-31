/-
Le Chen. Physical slope bounds and separated secants at a fixed positive fraction. Book,
Chapters 14 and 15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesTarget

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

universe u

/-- A08. The sole estimate assumed is the conclusion of A04 at this fraction.
The physical bounds and the secants use one choice of constants before the
diagram space, as required by the ordinary segment and local cover estimates. -/
def PriceSlopesSupply : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    (∃ a ∈ Ioc (0 : ℝ) (1/4), ∃ γ : ℝ, 0 < γ ∧ ∃ C₀ : ℝ, 0 < C₀ ∧
      Ages.AtFraction.{u} α (fun X => X.SpeedInput a γ C₀)) →
    PriceSlopes.{u} α

end TetrominoDeposition.Cell
