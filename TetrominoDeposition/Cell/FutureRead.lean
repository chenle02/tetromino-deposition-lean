/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.MovedRoute
public import TetrominoDeposition.Cell.ScoreReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {a s t : Time} {n : Counts} {b : Marks} {i x y q : ℤ}
  {g : Mark} {w : Set Time} {cs : List ℤ}

lemma choices_resume (hn : good n) (b : Marks) (a : Time) (z : ℤ) (v : Window)
    (side : EndFixed) :
    choices (elapsed a n) (resumeAt a (n,b)).2 z v side =
      choices n b z (moveWindow a v) side := by
  have he (x y : ℤ) :
      weightsAt (elapsed a n) (resumeAt a (n,b)).2 v.val.1 v.val.2 x y =
        weightsAt n b (a+v.val.1) (a+v.val.2) x y := by
    ext q
    exact exists_congr fun cs => (resume_routes hn a b).2 v y cs x q
  ext p
  simp only [choices,mem_ofPred_eq,passage_coe (elapsed_good hn a) v.property,
    passage_coe hn (moveWindow a v).property,he]
  rfl

lemma future_read (hn : good n) (hd : exactDepth n) (b : Marks) (a : Time) :
    readScores (resumeAt a (n,b)) = laterScores a (scores n b) := by
  funext z v side u
  change chooseScore (tested (elapsed a n,(resumeAt a (n,b)).2) z v side) side u =
    scores n b z (moveWindow a v) side u
  rw [tested_eq (elapsed_good hn a),choices_resume hn,choose_eq hn hd]

lemma later_meas (a : Time) : Measurable (laterScores a) :=
  by unfold laterScores; fun_prop

end TetrominoDeposition.Cell
