/-
Le Chen. Eligibility of a proposed launch from the retained past. Book, Chapter 13.
-/
module

public import TetrominoDeposition.Cell.ReadProposal

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

theorem eligibility : Eligibility := by
  constructor
  · intro u r T
    refine ⟨readOpenOrigin u r T,readTest u r T,readOpen_meas u r T,readTest_meas u r T,?_⟩
    intro p hp t ht i
    exact ⟨readOpen_eq hp ht u r i,readTest_eq hp ht u r i⟩
  · intro u r t hrt p hp i
    exact ⟨origin_no_launch hp u r,origin_launch hp u hrt,eligible_near u r t p i,
      fun _ _ h => pretest_mask hp h (lt_of_le_of_lt bot_le hrt) u r i,
      fun _ h => tested_ancestor hp u hrt h⟩

end TetrominoDeposition.Cell
