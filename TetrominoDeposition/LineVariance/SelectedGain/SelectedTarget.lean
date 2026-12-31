/-
Le Chen. T:line-variance. Assembly of the deterministic input to L:jar-price, Chapter 13. Statement
only.
-/
module

public import TetrominoDeposition.LineVariance.SelectedGain.BoxTarget
public import TetrominoDeposition.LineVariance.SelectedGain.ChoiceTarget
public import TetrominoDeposition.LineVariance.LastChange.ChangeTarget

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.SelectedGain

/-- The five inputs supply detection in boxes, transport, selection on
ordinary words, the witness and the window decomposition with counts.
The conclusion is the entire C13 input, including disjointness on all
good histories and the gain on the unclipped word. -/
def SelectedFromChange : Prop :=
  BoxDetection → WordTransfer → InvariantChoice → LastChange.WordChange →
    SelectedSpacing.WindowRecords.{0} → AncestorGain.SelectedGaps

end TetrominoDeposition.LineVariance.SelectedGain
