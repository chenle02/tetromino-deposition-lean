/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.ScoreChoices

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {side : EndFixed} {w : Window}
  {z x y i q : ℤ} {u v : ℝ} {p : ℤ × ℤ}

lemma score_is_max (hn : good n) (he : exactDepth n) :
    IsGreatest (pay side u '' choices n b z w side) (lineScore n b z w side u) := by
  obtain ⟨q,hq,_⟩ := zero_choice hn b z w side
  exact (show (choices n b z w side).Nonempty from ⟨_,hq⟩).image (pay side u)
    |>.isGreatest_csSup ((finite_choices hn he).image _)

lemma lineScore_nonneg (hn : good n) (he : exactDepth n) :
    0 ≤ lineScore n b z w side u := by
  obtain ⟨q,hq,h⟩ := zero_choice hn b z w side
  refine le_trans ?_ ((score_is_max hn he).2 (mem_image_of_mem _ hq))
  cases side <;> simpa [pay,EndFixed.start,EndFixed.finish] using h

lemma least_winner (hn : good n) (he : exactDepth n) :
    IsLeast (winners n b z w side u) (scores n b z w side u).2 := by
  have hf : (winners n b z w side u).Finite := by
    apply ((finite_choices (b := b) (z := z) (w := w) (side := side) hn he).image
      Prod.fst).subset
    rintro i ⟨q,hq,_⟩
    exact ⟨(i,q),hq,rfl⟩
  obtain ⟨⟨i,q⟩,hm,hm'⟩ :=
    (score_is_max (b := b) (z := z) (w := w) (side := side) (u := u) hn he).1
  exact (show (winners n b z w side u).Nonempty from
    ⟨i,q,hm,hm'⟩).isLeast_csInf hf

end TetrominoDeposition.Cell
