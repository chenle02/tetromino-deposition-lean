/-
Le Chen. T:line-variance, statement only. L:jar-variance, Chapter 13.
-/
module

public import TetrominoDeposition.LineVariance.LineVarianceTarget
public import TetrominoDeposition.EveryJar.MeetingTarget
public import TetrominoDeposition.LineVariance.AncestorGain.PriceTarget
public import TetrominoDeposition.LineVariance.SummedGain.PriceSumTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

namespace TetrominoDeposition.LineVariance.LineLowerBound

/-- Sum the prices at each separation, then the separations up to
the variance-dependent cutoff. Part (a) supplies the lower bound
at short times. One absolute constant works for every jar and time,
including time zero and the case of an empty separation range. -/
def VarianceFromPrices.{u} : Prop :=
  LineModel.{u} → EveryJar.JarMeeting.{u} → SummedGain.PriceSum.{u} →
    AncestorGain.JarPrice.{u} → LogarithmicLower.{u} → EveryJarLower.{u}

end TetrominoDeposition.LineVariance.LineLowerBound
