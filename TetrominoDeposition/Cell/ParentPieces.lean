/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.FollowJoin

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

lemma selected_end (n : Counts) (C : Parents) (w : Set Time) (y : ℤ) :
    (selected n C w y).2.1 = y + (selected n C w y).1.sum := rfl

lemma selected_stays (n : Counts) (C : Parents) (w : Set Time) (y : ℤ) :
    (selected n C w y).2.2 = ((selected n C w y).1.count 0 : ℤ) := rfl

lemma selected_pieces (hn : good n) (hc : Legal b C) (hw : BddAbove (a ∪ d))
    (sep : ∀ u ∈ a, ∀ v ∈ d, u < v) (y : ℤ) :
    let p := selected n C (a ∪ d) y
    let l := selected n C d y
    let h := selected n C a l.2.1
    p.1 = l.1 ++ h.1 ∧ p.2.1 = h.2.1 ∧ p.2.2 = h.2.2 + l.2.2 := by
  intro p l h
  have hl : follows n C d y l.1 := selected_spec hn hc (hw.mono subset_union_right) y
  have hh : follows n C a (y + l.1.sum) h.1 := selected_spec hn hc (hw.mono subset_union_left) l.2.1
  have he : p.1 = l.1 ++ h.1 := ((follows_iff hn hc hw).mp (follow_join sep hl hh)).symm
  refine ⟨he,?_,?_⟩
  · change y + p.1.sum = y + l.1.sum + h.1.sum
    rw [he,List.sum_append,add_assoc]
  · change (p.1.count 0:ℤ) = (h.1.count 0:ℤ) + (l.1.count 0:ℤ)
    rw [he,List.count_append,Nat.cast_add,add_comm]

end TetrominoDeposition.Cell
