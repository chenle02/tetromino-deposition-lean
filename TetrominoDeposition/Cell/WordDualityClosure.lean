/-
Le Chen. Finite backward words and the graphical searches on the line. Book, Chapters 13 and
14. As credited in Chapter 13, the competing-source comparison was suggested by the Hexagon preprint
on planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.LineWord

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Competition

theorem wordDuality : WordDuality := by
  refine ⟨evaluate_search,?_⟩
  intro n hn s t hst
  exact ⟨fun Λ => ⟨columns_good hn _,schedule_exists hn.1 _ _ _,fun _ hg => hg.flow_eq hn⟩,
    eventual_search hn hst⟩

end TetrominoDeposition.Cell
