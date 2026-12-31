/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.RelevantScalesClosure
public import TetrominoDeposition.Cell.TrackingCostClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem scaleTracking : ScaleTracking :=
  ⟨relevantScales,trackingCost⟩

end TetrominoDeposition.Cell
