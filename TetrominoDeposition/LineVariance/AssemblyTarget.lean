/-
Le Chen. T:line-variance, top assembly. Statement only. Book, Chapter 1.
-/
module

public import TetrominoDeposition.LineVariance.CountLowerTarget
public import TetrominoDeposition.LineVariance.PoissonUpperTarget
public import TetrominoDeposition.LineVariance.LineLowerBound.VarianceTarget

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance

open EveryJar

/-- Assemble the three bounds and the second moment at the same universe.
The two Poisson estimates share G3. C9 takes the line model, the race and
the three clock statements. C10–C11 supply the selected gaps for C13.
C15 takes the logarithmic lower bound obtained in part (a). -/
def LineVarianceAssembly.{u} : Prop :=
  FiniteSecondMoment.{u} → LineModel.{u} →
  CountLowerBounds.{u} → PoissonUpper → PoissonVarianceTransfer.{u} →
  JarMeeting.{u} → JarRace → JarWordLaw.{u} → JarReassignment → JarPairedWords.{u} →
  (LineModel.{u} → JarRace → JarWordLaw.{u} → JarReassignment → JarPairedWords.{u} →
    JarHingeGain.{u}) →
  AncestorGain.SelectedGaps → SelectedSpacing.JarSpacing.{u} → AncestorGain.PriceFromGaps.{u} →
  SummedGain.PriceSum.{u} → LineLowerBound.VarianceFromPrices.{u} →
  HeightVarianceOnLine.{u}

end TetrominoDeposition.LineVariance
