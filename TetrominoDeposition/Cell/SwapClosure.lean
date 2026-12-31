/-
Clock exchanges in the book follow the all-sticky draft directed by James Stephens, Section
28, and the planar FPP-fluctuations argument.
-/
module

public import TetrominoDeposition.Cell.AssignmentLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Fixed deterministic exchanges and fresh fillings on both halves. -/
theorem deterministicExchanges : DeterministicExchanges := by
  refine ⟨fun b => ⟨exchange_twice b,fill_twice b,flip_fill b,
    fun c => ⟨exchange_commute b c,fill_nested b c⟩⟩,?_⟩
  intro α Ω _ P _ N B h
  have := stored_prob h
  exact ⟨Measure.measurePreserving_swap,fun b => ⟨exchange_law h b,fill_law h b⟩,assignment_law h⟩

end TetrominoDeposition.Cell
