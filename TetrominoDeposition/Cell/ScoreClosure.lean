/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.ExpectedScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- Scores in both directions, including the position of the first
maximizer and joint spatial stationarity for an arbitrary mark law. -/
theorem scoreLaws.{u} : ScoreLaws.{u} := by
  refine ⟨fun _ hn he => score_pointwise hn he,
    ⟨readScores,scores_meas,fun _ hn he => scores_eq hn he⟩,?_⟩
  intro μ _ Ω _ P _ N B h
  refine ⟨score_field_law h,?_⟩
  intro z w side u
  obtain ⟨hi,hl,hu⟩ := lineScore_mean h z w side u
  exact ⟨hi,hl,hu,lineScore_difference h z w side u⟩

end TetrominoDeposition.Cell
