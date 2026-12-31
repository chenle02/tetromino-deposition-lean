/-
Le Chen. I10i V.1. P:sh-bar-count, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Loss

@[expose] public section

namespace TetrominoDeposition.Sh

universe u

theorem uprightExposure : UprightExposure.{u} :=
  ⟨Upright.Trace.loss, Upright.Trace.winners⟩

end TetrominoDeposition.Sh
