/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.ScorePick
public import TetrominoDeposition.Cell.ProbeChoice

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {side : EndFixed} {w : Window}
  {z x y i q : ℤ} {u v : ℝ} {p : ℤ × ℤ}

def readScores (r : Counts × Marks) : ScoreField :=
  fun z w side u => chooseScore (tested r z w side) side u

lemma tested_meas (z : ℤ) (w : Window) (side : EndFixed) (p : ℤ × ℤ) :
    MeasurableSet {r | p ∈ tested r z w side} :=
  (probe_meas _ _ _ _).inter (probe_meas _ _ _ _).compl

theorem scores_meas : Measurable readScores := by
  refine Measurable.of_eval fun z => Measurable.of_eval fun w => Measurable.of_eval fun side =>
    Measurable.of_eval fun u => ?_
  refine measurable_pick (p := fun r => firstTest (tested r z w side) side u)
    (f := fun _ p => (pay side u p,p.1)) ?_ (fun _ => measurable_const) measurable_const
  exact fun p => (tested_meas z w side p).inter (test_forall fun q =>
    test_imp (tested_meas z w side q) (test_const
      (pay side u q ≤ pay side u p ∧ (pay side u q = pay side u p → p.1 ≤ q.1))))

lemma scores_eq (hn : good n) (hd : exactDepth n) (b : Marks) :
    readScores (n,b) = scores n b := by
  funext z w side u
  rw [readScores,tested_eq hn,choose_eq hn hd]

lemma scores_shift (hn : good n) (hd : exactDepth n) (b : Marks) (d : ℤ) :
    readScores (shift d n,shiftMarks d b) = shift d (scores n b) := by
  funext z w side u
  rw [readScores,tested_shift hn,tested_eq hn,choose_eq hn hd]
  rfl

end TetrominoDeposition.Cell
