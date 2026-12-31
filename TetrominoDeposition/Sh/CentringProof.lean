/-
Le Chen. P:sh-chord A5, the strict chord for a marked jar. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Centring.FromIteration
public import TetrominoDeposition.Sh.Chord.MedianIteration.Iterate.Closure

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe w

namespace Link

/-- using A4c on the complete marked record and on the clock space. -/
theorem centring : Centring.{w} :=
  Centring.fromIteration markStripIteration.{0} markStripIteration.{w}

theorem markMeanTail : MarkMeanTail.{w} := centring.{w}.1

theorem markJoinDeficit : MarkJoinDeficit.{w} := centring.{w}.2.1

theorem markBiasBound : MarkBiasBound.{w} := centring.{w}.2.2.1

end Link

/-- E:sh-chord-1, with γ, U and C chosen before the clock space. -/
theorem chordStrict : ChordStrict.{w} := Link.centring.{w}.2.2.2

end TetrominoDeposition.Sh
