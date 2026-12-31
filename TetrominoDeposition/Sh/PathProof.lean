/- Le Chen. T:sh-order (U2). -/
module

public import TetrominoDeposition.Sh.Columns
public import TetrominoDeposition.Sh.Cut

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh

open Graphical Cell

/-- U2. The physical inputs and both column conversions use the same
clock space as the path law. No variance or speed bound is assumed. -/
theorem pathLayer.{u} : PathLayer.{u} :=
  ⟨physicalInputs, physicalScores, wordLaw, cutLaw, pathMaxima, scoreMaxima,
    cellRecovery, squareConversion, barConversion, flatColumns⟩

end TetrominoDeposition.Sh
