/-
Le Chen. Both standard deviation lower bounds in the late regime. Book L:rc-late, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.LateLower.Conditional
public import TetrominoDeposition.Ring.BlockReplace.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

/-- Apply the confirmed one-block replacement estimate to the
complete-block projection. -/
theorem lateLower.{u} : LateLower.{u} :=
  lateLower_of.{u} blockReplace.{u}

end TetrominoDeposition.Ring
