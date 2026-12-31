/-
Le Chen. Two competing backward searches, in physical units. Book, Chapters 13, 14 and 15. As
credited in Chapter 13, the comparison of competing sources was suggested by the Hexagon preprint on
planar first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.ScoreSpread

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Z W : Board} {i j k : ℤ} {e : Bool} {Y V : Pair}

lemma image_neighbor (h : ¬(i = k ∧ j = k+1)) (h' : ¬(i = k+1 ∧ j = k)) :
    (imageSite k j = imageSite k i - 1 ∨ imageSite k j = imageSite k i + 1) ↔
    (j = i - 1 ∨ j = i + 1) := by
  unfold imageSite
  split_ifs <;> omega

lemma spread_image (Z : Board) (e : Bool)
    (h : ¬(i = k ∧ j = k+1)) (h' : ¬(i = k+1 ∧ j = k)) :
    spread (insertValue Z k ⊥) (imageSite k i) e (imageSite k j) =
      spread Z i e j := by
  simp only [spread, insert_image, (image_inj k).eq_iff, image_neighbor h h']

lemma cut_range (Z : Board) (k i : ℤ) (e : Bool) :
    k-1 ≤ nextCut Z k i e ∧ nextCut Z k i e ≤ k+1 := by
  unfold nextCut
  split_ifs <;> omega

lemma vacancy_far (Z : Board) (e : Bool) (h : j < k ∨ k+2 < j) :
    spread (insertValue Z k ⊥) (imageSite k i) e j =
      insertValue (spread Z i e) (nextCut Z k i e) (residual Z k i e) j := by
  obtain ⟨hl,hr⟩ := cut_range Z k i e
  rcases h with h|h
  · rw [insert_left _ _ (by omega)]
    have eq : imageSite k j = j := ite_eq_left (by omega)
    have hh := spread_image (i := i) (j := j) (k := k) Z e (by omega) (by omega)
    rwa [eq] at hh
  · rw [insert_right _ _ (by omega)]
    have eq : imageSite k (j-1) = j := by
      rw [imageSite, ite_eq_right (by omega)]
      omega
    have hh := spread_image (i := i) (j := j-1) (k := k) Z e (by omega) (by omega)
    rwa [eq] at hh

end Competition

end TetrominoDeposition.Cell
