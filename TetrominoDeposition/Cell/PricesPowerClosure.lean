/-
Le Chen. Proof of `PricesFromPower`: the slab lemma, the contact recursion (F08), the
price count and the wait count (F13) in a row. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PricesPowerTarget
public import TetrominoDeposition.Cell.PricesWaitClosure
public import TetrominoDeposition.Cell.ContactSurgeryClosure
public import TetrominoDeposition.Cell.SlabClosure

@[expose] public section

namespace TetrominoDeposition.Cell

open Rate

universe u

variable {α : unitInterval}

/-- The time near a tie from the slab lemma and the redraw. -/
theorem pricedContacts_of_slab (hα : 0 < (α:ℝ)) (hL : LocalCover.{u} α)
    (hW : SlabWinner.{u} α) : PricedContacts.{u} α :=
  pricedFromRecursion α hα priceCount
    (recursionFromSurgery α hα hW (Competition.redrawCost_of_range α (rangeFromCover α hα hL)))

/-- Both leaves from the slope bounds and the power inputs. -/
theorem pricesFromPower : PricesFromPower.{u} := by
  intro α hα hS hP hC I hI hB hD hR
  have hL : LocalCover.{u} α := coverFromComparison α hα hS (comparisonSupply α hα)
  have hT : PricedContacts.{u} α :=
    pricedContacts_of_slab hα hL (slab_lemma hα hS hL hP hC hI hB hD hR)
  exact ⟨hT, pricesFromContacts α hα hS hT⟩

end TetrominoDeposition.Cell
