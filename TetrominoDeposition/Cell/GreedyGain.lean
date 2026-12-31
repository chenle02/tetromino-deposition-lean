/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.LaterWindow

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t r a : Time} {v w : Window} {side : EndFixed}
  {x y z i j q k : ℤ} {u p : ℝ}

lemma gain_bound (hn : good n) (hd : exactDepth n) (b : Marks) (a T : Time)
    (side : EndFixed) (u : ℝ) (m : ℕ) (z : ℤ) :
    let X := laterScores a (scores n b)
    (∑ i, blockGains side u T m X z i) ≤ (X z (initialWindow ((m : Time)*T)) side u).1 := by
  induction m generalizing z a with
  | zero =>
    simp only [Fintype.sum_empty]
    exact lineScore_nonneg hn hd
  | succ m ih =>
    cases side
    · have hj := join_gain hn hd b a (m*T) T z .output u
      simp only [blockGains,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
        Nat.cast_succ,add_mul,one_mul]
      exact le_trans (add_le_add_right (ih a _) _) hj
    · have hj := join_gain hn hd b a T (m*T) z .input u
      simp only [blockGains,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ,
        Nat.cast_succ,add_mul,one_mul,add_comm (m*T : Time) T,later_add]
      simp only [later_add] at hj
      exact le_trans (add_le_add_right (ih (a+T) _) _) hj

lemma gain_sum (hn : good n) (hd : exactDepth n) (b : Marks) (T : Time)
    (side : EndFixed) (u : ℝ) (m : ℕ) (z : ℤ) :
    let X := scores n b
    (∑ i, blockGains side u T m X z i) ≤ (X z (initialWindow ((m : Time)*T)) side u).1 := by
  simpa only [later_zero] using gain_bound hn hd b 0 T side u m z

end TetrominoDeposition.Cell
