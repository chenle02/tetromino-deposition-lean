/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.ReadBlocks

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma past_gain (X : ScoreField) (a T : Time) (u : ℝ) (m : ℕ) (z : ℤ)
    (h : (m : Time)*T ≤ a) :
    blockGains .output u T m (historyField a (earlierScores a X)) z =
      blockGains .output u T m X z := by
  induction m generalizing z with
  | zero => rfl
  | succ m ih =>
    rw [Nat.cast_succ,add_mul,one_mul] at h
    have ha : (m : Time)*T ≤ a := le_self_add.trans h
    have e : laterScores (m*T) (historyField a (earlierScores a X)) z (initialWindow T) =
        laterScores (m*T) X z (initialWindow T) := by
      exact dite_eq_left h
    simp only [blockGains,e,ih _ ha]

lemma first_block (a : Time) (T : Time) (ha : T ≤ a) (z : ℤ) (u : ℝ) (X : ScoreField) :
    historyField a (earlierScores a X) z (initialWindow T) .input u =
      X z (initialWindow T) .input u := by
  simp [historyField,initialWindow,ha,earlierScores]

end TetrominoDeposition.Cell
