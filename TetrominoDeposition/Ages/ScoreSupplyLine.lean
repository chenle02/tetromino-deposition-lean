/-
Le Chen. The existing six line results for the conditional age tests. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ClockInput
public import TetrominoDeposition.Cell.PassageClosure
public import TetrominoDeposition.Exchange.Proof
public import TetrominoDeposition.Cell.CellTiltClosure
public import TetrominoDeposition.Cell.ScoreClosure
public import TetrominoDeposition.Cell.RestartClosure
public import TetrominoDeposition.Cell.FreshClosure

@[expose] public section

namespace TetrominoDeposition.Ages

open Cell

/-- The six results in the order of ClockInput.lean. -/
theorem lineSupply.{v} : LineInput.{v} :=
  ⟨passageComposition, Exchange.exchangeStarts, cellTilt, scoreLaws, markedRestart, freshRegions⟩

end TetrominoDeposition.Ages
