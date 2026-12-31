/-
Le Chen. T:sh-order, I10f. P:sh-bar-count IV.1. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofFinish

@[expose] public section

namespace TetrominoDeposition.Sh

/-- The flat and narrow shortfalls, a gain on returning to a prescribed
site, and both box bounds with a common lower probability. -/
theorem uprightForce.{u} : UprightForce.{u} := by
  intro paths S g hs hg hf ht hp _joins _support hc _intervals hr assoc box
  exact Upright.Forcing.force paths hs hg hf ht hp hc hr assoc box

end TetrominoDeposition.Sh
