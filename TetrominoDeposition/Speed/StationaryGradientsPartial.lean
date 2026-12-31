/-
Le Chen. The target `StationaryGradients` with its two open clauses as hypotheses. No new
mathematics: the four proved clauses are gradientMoment (a), gradientContraction (b1),
ageContraction (b2) and slopeZeroReduction. The type is used unchanged.
-/
module

public import TetrominoDeposition.Speed.GradientMoment
public import TetrominoDeposition.Speed.GradientContraction
public import TetrominoDeposition.Speed.AgeContraction
public import TetrominoDeposition.Speed.SlopeZero

@[expose] public section

namespace TetrominoDeposition.Speed

/-- `StationaryGradients` from two clauses, hypotheses here, proved in other files. -/
theorem stationaryGradients_of_open.{v} (hc : AverageTight.{v}) (hd : LocalLimits.{v}) :
    StationaryGradients.{v} :=
  ⟨gradientMoment, gradientContraction, ageContraction, hc, hd, slopeZeroReduction⟩

end TetrominoDeposition.Speed
