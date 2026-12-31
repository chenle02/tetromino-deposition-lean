module

public import TetrominoDeposition.Cell.AxisMotion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The same reader serves every cut. Each fixed cut produces two
independent halves with the initial field law. -/
theorem axisTranslation : AxisTranslation := by
  refine ⟨axisReader,axis_meas,axis_eq,?_⟩
  intro α Ω _ P _ N B h
  exact ⟨clock_paths h,axis_law h⟩

end TetrominoDeposition.Cell
