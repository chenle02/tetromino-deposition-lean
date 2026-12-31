/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.RaceInduction
public import TetrominoDeposition.Cell.VacancyLeft

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

theorem wordCompetition : WordCompetition := by
  refine ⟨assign_bij, spread_vacant, vacancy, ?_⟩
  intro n hn a w
  exact dominates_of_aligned _ (aligned_fold w (beginRace n a) (aligned_start n hn a))

end TetrominoDeposition.Cell
