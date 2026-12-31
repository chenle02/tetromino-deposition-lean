/-
Reversed endpoints on the line. Book, Chapter 10 (L:exchange-starts). Statement only.
-/
module

public import TetrominoDeposition.Graphical.Target

@[expose] public section

open TetrominoDeposition.Graphical

namespace TetrominoDeposition.Exchange

/-- Two routes with reversed earlier endpoints can be replaced on the
same window with those endpoints exchanged and their total weight unchanged. -/
def ExchangeStarts : Prop :=
  ∀ (n : Counts) (b : Marks), regular n →
  ∀ s t : Time, s ≤ t →
  ∀ x y : ℤ, x < y →
  ∀ (stepsX stepsY : List ℤ) (xStart yStart wX wY : ℤ),
    (stepsX, xStart, wX) ∈ routes n b s t x →
    (stepsY, yStart, wY) ∈ routes n b s t y →
    xStart ≥ yStart →
    ∃ (stepsX' stepsY' : List ℤ) (wX' wY' : ℤ),
      (stepsX', yStart, wX') ∈ routes n b s t x ∧
      (stepsY', xStart, wY') ∈ routes n b s t y ∧
      wX' + wY' = wX + wY

end TetrominoDeposition.Exchange
