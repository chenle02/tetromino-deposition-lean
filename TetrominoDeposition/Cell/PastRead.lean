/-
Le Chen. The deterministic cut in the line model. Book, Chapters 2 and 4.
-/
module

public import TetrominoDeposition.Cell.RestartTarget
public import TetrominoDeposition.Cell.ScoreReader

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {a s t : Time} {n : Counts} {b : Marks} {i x y q : ℤ}
  {g : Mark} {w : Set Time} {cs : List ℤ}

lemma stop_twice (hn : regular n) (b : Marks) (ht : t ≤ a) :
    stopped (stopped n b a).1 (stopped n b a).2 t = stopped n b t := by
  apply Prod.ext
  · funext i r
    simp [stopped,min_assoc,min_eq_left ht]
  · funext p
    simp only [stopped,min_eq_left ht]
    by_cases h : p.2 < n p.1 t
    · simp only [ite_eq_left h,ite_eq_left (h.trans_le ((hn p.1).2.1 ht))]
    · simp only [ite_eq_right h]

lemma past_probe (hn : regular n) (b : Marks) {v : Window} (hv : v.val.2 ≤ a) :
    probe v x y q (stopped n b a) ↔ probe v x y q (n,b) := by
  obtain ⟨_,_,he⟩ := flow_causal reads_raise v.val.1 v.val.2 y
  simp only [probe,he,stop_twice hn b hv]

lemma past_read (hn : good n) (hd : exactDepth n) (b : Marks) (a : Time) :
    earlierScores a (readScores (stopped n b a)) = earlierScores a (scores n b) := by
  rw [← scores_eq hn hd]
  funext z v side u
  simp only [earlierScores,readScores,tested,past_probe hn.1 b v.property]

lemma earlier_meas (a : Time) : Measurable (earlierScores a) := by
  unfold earlierScores
  fun_prop

end TetrominoDeposition.Cell
