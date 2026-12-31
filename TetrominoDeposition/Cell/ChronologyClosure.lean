/-
Le Chen. Chronological decisions in a finite box of candidate launches. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.FieldRepresentation

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem chronologicalTrials : ChronologicalTrials := by
  intro Λ r T
  refine ⟨readBox_meas Λ r T,fun _ hn => readBox_spec hn Λ r T,?_⟩
  intro p hp J h
  refine ⟨h.distinct,fun _ hz => h.time hp hz,?_⟩
  intro δ u M
  exact ⟨keep_changes h hp δ u,box_representation h hp δ u⟩

end TetrominoDeposition.Cell
