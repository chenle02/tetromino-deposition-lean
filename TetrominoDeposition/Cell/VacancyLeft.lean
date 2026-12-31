/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.VacancyRight

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

lemma vacancy_left (Z : Board) (k : ℤ) :
    spread (insertValue Z k ⊥) (imageSite k (k+1)) true =
      insertValue (spread Z (k+1) true) (nextCut Z k (k+1) true)
        (residual Z k (k+1) true) := by
  funext j
  by_cases hr : j < k ∨ k+2 < j
  · exact vacancy_far Z true hr
  have ha : imageSite k (k+1) = k+2 := by rw [imageSite, ite_eq_right (by omega)]; omega
  have hb : insertValue Z k ⊥ k = Z k := insert_left _ _ le_rfl
  have hd : insertValue Z k ⊥ (k+2) = Z (k+1) := by
    rw [insert_right _ _ (by omega),show k+2-1 = k+1 by omega]
  have hc : residual Z k (k+1) true = min (Z k) (Z (k+1)) := by simp [residual]
  have hn : nextCut Z k (k+1) true = if Z k < Z (k+1) then k-1 else k := by
    simp [nextCut]
  rw [ha,hc,hn]
  rcases show j = k ∨ j = k+1 ∨ j = k+2 by omega with rfl|rfl|rfl
  · rw [at_other _ (by omega) (by intro; constructor <;> omega),hb]
    split
    next h =>
      rw [min_eq_left h.le,insertValue,ite_eq_right (by omega),ite_eq_left (by omega)]
    next h =>
      rw [insert_left _ _ le_rfl,at_neighbor _ (Or.inl (by omega)),max_eq_left (le_of_not_gt h)]
  · rw [at_neighbor _ (Or.inl (by omega)),hd,insert_mid,max_eq_right bot_le]
    split
    next h =>
      rw [insert_right _ _ (by omega), add_sub_cancel_right,at_neighbor _ (Or.inl (by omega)),
        max_eq_right h.le]
    next h => rw [insert_mid,min_eq_right (le_of_not_gt h)]
  · rw [at_launch,hd,insert_right _ _ (by split <;> omega),
      show k+2-1 = k+1 by omega,at_launch]

lemma vacancy (Z : Board) (k i : ℤ) (e : Bool) :
    spread (insertValue Z k ⊥) (imageSite k i) e =
      insertValue (spread Z i e) (nextCut Z k i e) (residual Z k i e) := by
  by_cases h : e = true ∧ (i = k ∨ i = k+1)
  · rcases h with ⟨rfl,rfl|rfl⟩
    · exact vacancy_right Z _
    · exact vacancy_left Z _
  exact vacancy_quiet Z (by grind)

end Competition

end TetrominoDeposition.Cell
