/-
Le Chen. T:sh-order, I3a with its inputs. The power bound for the score of the upright
bar, the last clause of L:sh-i3. Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.LineVariance.LineVarianceTarget
public import TetrominoDeposition.Sh.ChordTarget
public import TetrominoDeposition.Sh.UprightSmallTiltsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

/-- **I3a** from I1, part U3 of P:sh-chord and the variance bound of T:line-variance (c), the bound
of L:jar-variance that the book uses. -/
def UprightMeanPowerFromChord.{u} : Prop :=
  UprightGrowth.{u} → ChordVarianceTest.{u} → LineVariance.EveryJarLower.{u} →
    UprightMeanPower.{u}

end TetrominoDeposition.Sh
