module

public import TetrominoDeposition.Cell.Depth

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Flat construction for every marked rate-one input, including
realizability, deterministic pathwise uniqueness and all natural moments. -/
theorem flatConstruction.{u} : FlatConstruction.{u} := by
  refine ⟨cell_rule, reader_exists, fun α => ⟨bits_exist α, ?_⟩⟩
  intro S _ P _ N B h
  exact ⟨(endpoints h).1, (endpoints h).2, fun U hu =>
    ⟨reader_solution hu h, reader_moments hu h⟩⟩

end TetrominoDeposition.Cell
