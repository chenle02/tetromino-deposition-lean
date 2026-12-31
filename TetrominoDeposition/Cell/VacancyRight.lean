/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.VacancyQuiet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

lemma vacancy_right (Z : Board) (k : ℤ) :
    spread (insertValue Z k ⊥) (imageSite k k) true =
      insertValue (spread Z k true) (nextCut Z k k true) (residual Z k k true) := by
  funext j
  by_cases hr : j < k ∨ k+2 < j
  · exact vacancy_far Z true hr
  have ha : imageSite k k = k := ite_eq_left le_rfl
  have hb : insertValue Z k ⊥ k = Z k := insert_left _ _ le_rfl
  have hd : insertValue Z k ⊥ (k+2) = Z (k+1) := by
    rw [insert_right _ _ (by omega),show k+2-1 = k+1 by omega]
  have hc : residual Z k k true = min (Z k) (Z (k+1)) := by simp [residual]
  rw [ha,hc]
  rcases show j = k ∨ j = k+1 ∨ j = k+2 by omega with rfl|rfl|rfl
  · rw [at_launch,hb,insert_left,at_launch]
    unfold nextCut
    split_ifs <;> omega
  · rw [at_neighbor _ (Or.inr rfl),hb,insert_mid,max_eq_right bot_le]
    by_cases h : Z k ≠ ⊥ ∧ Z (k+1) ≤ Z k
    · have hm : nextCut Z k k true = k+1 := ite_eq_left ⟨rfl,rfl,h⟩
      rw [hm,insert_left _ _ le_rfl,at_neighbor _ (Or.inr rfl),max_eq_right h.2]
    · have hn : nextCut Z k k true = k := by
        simp [nextCut,h]
      have hz : Z k ≤ Z (k+1) := le_of_not_gt fun hlt =>
        h ⟨(bot_le.trans_lt hlt).ne', hlt.le⟩
      rw [hn,insert_mid,min_eq_left hz]
  · rw [at_other _ (by omega) (by intro; constructor <;> omega),hd]
    by_cases h : Z k ≠ ⊥ ∧ Z (k+1) ≤ Z k
    · have hm : nextCut Z k k true = k+1 := ite_eq_left ⟨rfl,rfl,h⟩
      rw [hm,show k+2 = k+1+1 by omega,insert_mid,min_eq_right h.2]
    · have hn : nextCut Z k k true = k := by simp [nextCut,h]
      have hz : Z k ≤ Z (k+1) := le_of_not_gt fun hlt =>
        h ⟨(bot_le.trans_lt hlt).ne', hlt.le⟩
      rw [hn,insert_right _ _ (by omega),show k+2-1 = k+1 by omega,
        at_neighbor _ (Or.inr rfl),max_eq_left hz]

end Competition

end TetrominoDeposition.Cell
