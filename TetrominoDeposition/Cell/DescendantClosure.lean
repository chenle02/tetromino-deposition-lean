/-
Le Chen. Marked descendants on the line. Book, Chapters 13 and 14.
-/
module

public import TetrominoDeposition.Cell.SeparationMass

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem descendantMass : DescendantMass.{u} := by
  intro α β Ω _ P _ N B h
  refine ⟨add_priorities h β,?_⟩
  intro R hr H
  refine ⟨priority_zero hr,moved_law h hr,turned_law h hr,?_⟩
  intro u r t _ Z D
  exact ⟨ancestor_meas h hr u r t,descendants_finite h hr u r t,
    fun _ hu => incoming_mass h hr hu u r t,separation_mean h hr u r t⟩

end TetrominoDeposition.Cell
