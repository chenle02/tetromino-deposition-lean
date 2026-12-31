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

def LeftAt (Y V : Pair) (j : ℤ) : Prop :=
  Y.right j ≤ Y.left j ∧ Y.left j ≤ V.left j

def RightAt (Y V : Pair) (j : ℤ) : Prop :=
  (Y.left j = ⊥ ∨ Y.left j < Y.right j) ∧ Y.right j ≤ V.right (j+1)

def Aligned (Y V : Pair) (k : ℤ) : Prop :=
  (∀ j ≤ k, LeftAt Y V j) ∧ ∀ j > k, RightAt Y V j

lemma LeftAt.score_eq (h : LeftAt Y V j) : score Y j = Y.left j :=
  max_eq_left h.1

lemma RightAt.score_eq (h : RightAt Y V j) : score Y j = Y.right j :=
  max_eq_right (h.1.elim (fun e => le_trans (le_of_eq e) bot_le) le_of_lt)

lemma RightAt.lt (h : RightAt Y V j) (hne : Y.right j ≠ ⊥) :
    Y.left j < Y.right j := by
  rcases h.1 with he|he
  · rw [he]
    exact bot_lt_iff_ne_bot.mpr hne
  exact he

lemma LeftAt.more (h : LeftAt Y V j) (i : ℤ) (e : Bool) : LeftAt Y (act V i e) j :=
  ⟨h.1,h.2.trans (spread_floor _ _ _ _)⟩

lemma RightAt.more (h : RightAt Y V j) (i : ℤ) (e : Bool) : RightAt Y (act V i e) j :=
  ⟨h.1,h.2.trans (spread_floor _ _ _ _)⟩

lemma Aligned.more (h : Aligned Y V k) (i : ℤ) (e : Bool) : Aligned Y (act V i e) k :=
  ⟨fun j hj => (h.1 j hj).more i e, fun j hj => (h.2 j hj).more i e⟩

lemma left_still (h : LeftAt Y V j) (v : ℤ) (he : j ≠ i)
    (ha : e = true → j ≠ i-1 ∧ j ≠ i+1) :
    LeftAt (act Y i e) (act V v e) j := by
  simpa only [LeftAt,act,at_other _ he ha] using h.more v e

lemma right_still (h : RightAt Y V j) (v : ℤ) (he : j ≠ i)
    (ha : e = true → j ≠ i-1 ∧ j ≠ i+1) :
    RightAt (act Y i e) (act V v e) j := by
  simpa only [RightAt,act,at_other _ he ha] using h.more v e

end Competition

end TetrominoDeposition.Cell
