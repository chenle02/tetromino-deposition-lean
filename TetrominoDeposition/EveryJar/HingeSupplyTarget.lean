/-
Le Chen. T:line-variance. Inputs to the hinge comparison, Chapter 13. Statement only.
-/
module

public import TetrominoDeposition.EveryJar.HingeTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.EveryJar

/-- G0 supplies the line moments and translation law. C7 supplies the
ordinary and enlarged searches on C8's letters. C8 supplies the box
schedule, the reassignment and the law of the paired words. -/
def JarHingeSupply.{u} : Prop :=
  LineVariance.LineModel.{u} → JarRace → JarWordLaw.{u} →
    JarReassignment → JarPairedWords.{u} → JarHingeGain.{u}

end TetrominoDeposition.EveryJar
