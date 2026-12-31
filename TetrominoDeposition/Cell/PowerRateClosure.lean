/-
Le Chen. L:power-rate, closed: the upper bound of E:power-cost from L:power-segment (the
typical score, the calm clocks and the closing estimate give the three parts of
`Rate.rateUpper_of_parts`), and the whole lemma from the three producers. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerRateUpper
public import TetrominoDeposition.Cell.PowerRateTypical
public import TetrominoDeposition.Cell.PowerRateStray
public import TetrominoDeposition.Cell.PowerRateClose
public import TetrominoDeposition.Cell.PowerRateBasics
public import TetrominoDeposition.Cell.PowerRateChoice

@[expose] public section

universe u

namespace TetrominoDeposition.Cell

open Rate

/-- The upper bound of E:power-cost from L:power-segment. -/
theorem rateUpperFromSegment : RateUpperFromSegment.{u} := fun _ hα hS I hI =>
  Rate.rateUpper_of_parts (Rate.typicalScore hα) (Rate.calmLikely hα hS) Rate.upperOfBoost I hI

/-- L:power-rate from L:power-segment. -/
theorem powerRate (α : unitInterval) (hα : 0 < (α:ℝ)) (hS : PowerSegment.{u} α) :
    PowerRate.{u} α := by
  obtain ⟨I, hI⟩ := rateBasicsSupply α hα
  obtain ⟨σ, C, hσ, hσ1, hC, hup⟩ := rateUpperFromSegment α hα hS I hI
  obtain ⟨c, hc0, hlow⟩ := hI.2.2.2.2
  have hB : PowerBounds I σ c C := fun b h0 h1 => ⟨hlow b h0 h1, hup b h0 h1⟩
  exact ⟨I, hI, ⟨σ, c, C, hσ, hσ1, hc0, hC, hB⟩, choiceFromBounds I σ c C hσ hc0 hC hB⟩

end TetrominoDeposition.Cell
