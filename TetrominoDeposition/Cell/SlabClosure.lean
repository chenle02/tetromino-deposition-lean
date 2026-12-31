/-
Le Chen. The slab lemma and the replacement away from the cut, assembled from their proved
parts. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.SlabRegionClosure
public import TetrominoDeposition.Cell.SlabReturnClosure
public import TetrominoDeposition.Cell.SlabPathClosure
public import TetrominoDeposition.Cell.SlabWinnerClosure
public import TetrominoDeposition.Cell.LateReplacementClosure

@[expose] public section

open Set

namespace TetrominoDeposition.Cell

open Rate

universe u

variable {α : unitInterval} {I : ℝ → ℝ}

/-- L:fixed-slab from the earlier units. -/
theorem slab_lemma (hα : 0 < (α:ℝ)) (hS : PriceSlopes.{u} α) (hL : LocalCover.{u} α)
    (hP : PowerSegment.{u} α) (hC : PowerConnection.{u} α) (hI : RateBasics.{u} α I)
    (hB : ∃ σ c C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < c ∧ 0 < C ∧ PowerBounds I σ c C) (hD : Doubling I)
    (hR : PowerReturn.{u} α I) : SlabWinner.{u} α :=
  slabWinner α hα (slabPath α hα hS hL hP) (slabRegion α hα hL) I hI
    (slabReturn α hα hC I hI hB hD hR)

/-- The replacement at every counted site away from the cut. -/
theorem late_replacement (hα : 0 < (α:ℝ)) (hS : PriceSlopes.{u} α) (hL : LocalCover.{u} α)
    (hP : PowerSegment.{u} α) (hC : PowerConnection.{u} α) (hI : RateBasics.{u} α I)
    (hB : ∃ σ c C : ℝ, 0 < σ ∧ σ < 1 ∧ 0 < c ∧ 0 < C ∧ PowerBounds I σ c C) (hD : Doubling I)
    (hR : PowerReturn.{u} α I) : LateReplacement.{u} α :=
  lateReplacementSupply α hα (slab_lemma hα hS hL hP hC hI hB hD hR) slabGain

end TetrominoDeposition.Cell
