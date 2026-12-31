/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.LegBound

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t r a : Time} {v w : Window} {side : EndFixed}
  {x y z i j q k : ℤ} {u p : ℝ}

def spanWindow (a t : Time) : Window := ⟨(a,a+t),le_self_add⟩

lemma move_initial (a t : Time) : moveWindow a (initialWindow t) = spanWindow a t := by
  apply Subtype.ext
  simp [moveWindow,initialWindow,spanWindow]

lemma later_add (X : ScoreField) (a t : Time) :
    laterScores t (laterScores a X) = laterScores (a+t) X := by
  funext z v
  unfold laterScores
  congr 1
  apply Subtype.ext
  simp [moveWindow,add_assoc]

lemma later_zero (X : ScoreField) : laterScores 0 X = X := by
  funext z v
  unfold laterScores
  congr 1
  apply Subtype.ext
  simp [moveWindow]

lemma later_win (hn : good n) (hd : exactDepth n) (b : Marks) (a t : Time)
    (z : ℤ) (side : EndFixed) (u : ℝ) :
    let p := laterScores a (scores n b) z (initialWindow t) side u
    leg n b a (a+t) (side.start z p.2) (side.finish z p.2) u p.1 := by
  simp only [laterScores,move_initial]
  exact winning_leg hn hd b (spanWindow a t) z side u

lemma join_gain (hn : good n) (hd : exactDepth n) (b : Marks) (a s t : Time)
    (z : ℤ) (side : EndFixed) (u : ℝ) :
    let X := laterScores a (scores n b)
    let p := match side with
      | .input => X z (initialWindow s) side u
      | .output => laterScores s X z (initialWindow t) side u
    let q := match side with
      | .input => laterScores s X (z+p.2) (initialWindow t) side u
      | .output => X (z+p.2) (initialWindow s) side u
    p.1 + q.1 ≤ (X z (initialWindow (s+t)) side u).1 := by
  cases side
  · dsimp only
    rw [later_add]
    have h := later_win hn hd b (a+s) t z .output u
    have g := leg.join hn le_self_add le_self_add
      (later_win hn hd b a s _ .output u) h
    rw [add_assoc] at g
    rw [add_comm]
    conv_rhs => rw [laterScores,move_initial]
    exact leg.to_output (v := spanWindow a (s+t)) g hn hd
  · dsimp only
    rw [later_add]
    have h := later_win hn hd b a s z .input u
    have g := leg.join hn le_self_add le_self_add h
      (later_win hn hd b (a+s) t _ .input u)
    rw [add_assoc] at g
    conv_rhs => rw [laterScores,move_initial]
    exact leg.to_input (v := spanWindow a (s+t)) g hn hd

end TetrominoDeposition.Cell
