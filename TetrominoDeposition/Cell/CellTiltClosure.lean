/-
Le Chen. The single cell on the line, score and height, reflection, and tilt. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.LinearTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The one-cell speed is even, with the sharp linear lower coefficient α.
At zero tilt the incoming score recovers the full flat trajectory. -/
theorem cellTilt.{u} : CellTilt.{u} := by
  refine ⟨tilt_identity,cell_reflection,fun α hα => ⟨cell_mass α,?_⟩⟩
  intro S _ P _ N B h
  have hi := cell_inputs h
  refine ⟨hi,spatial_record_law h,fun _ hh => flat_score h hh,cell_convex h,
    speed_tilt hi .output,?_⟩
  intro u
  obtain ⟨hl,hu⟩ := speed_bounds hi .output u
  exact ⟨cell_even h u,minimum_zero h u,max_le hl (velocity_abs h hα u),hu⟩

end TetrominoDeposition.Cell
