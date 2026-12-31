/-
Le Chen. The join of step 1 of T:goe-flat: C:goe-variance in conditional form, on clock spaces
in `Type`, with the constants supplied by the export. Still conditional on T:goe-flat, the
hypothesis FlatConvergence inside FlatVarianceTarget. Book, Chapter 1.
-/
module

public import TetrominoDeposition.Goe.VarianceTarget
import TetrominoDeposition.Goe.ConstantsClosure
import TetrominoDeposition.Goe.VarianceClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Goe

/-- **C:goe-variance in conditional form**, on clock spaces in `Type`. The convergence in law of
T:goe-flat is a hypothesis of the target, proved in Goe/FlatLawClosure.lean. -/
theorem flatVarianceJoin : FlatVarianceTarget.{0} := flatVariance lineConstants

end TetrominoDeposition.Goe
