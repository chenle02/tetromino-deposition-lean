/-
Le Chen. Two extra launches following a shared optimum. Book, Chapters 13, 14 and 15. Chapter 13 of
the book credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.VacancyWait

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {w v : List Launch}

variable {d : Bool}

lemma Waiting.raise (ht : Waiting d k p h x r x) (e : Bool) :
    Waiting d k (send p (none,e)) h x r (x+1) := by
  refine ⟨ht.cut,ht.valid.extra e,ht.win,?_⟩
  change _ ≤ chooseBoard (!d) (act p.enlarged (p.cut+1) e) (k+1) + _
  rw [chosen_act,ht.cut,at_launch,WithBot.coe_add,WithBot.coe_one,
    add_right_comm]
  exact add_le_add ht.gap le_rfl

lemma Waiting.jump (ht : Waiting d k p h x r (x+1)) :
    Carries d (send p (none,true)) h x r := by
  refine ⟨k+lane d,ht.win,ht.gap.trans (add_le_add ?_ le_rfl)⟩
  change _ ≤ chooseBoard (!d) (act p.enlarged (p.cut+1) true) (k+lane d+lane d)
  rw [chosen_act,ht.cut]
  apply from_center
  cases d <;> simp [lane]

lemma launch_gain (ht : Waiting d k p (suffixHeight u v) x r x)
    (hd : decides x r d) (hw : room k v) :
    Carries d (v.foldl send p) (fun j => u*(j:ℝ)) x r := by
  obtain ⟨A,B,C,e,rfl,he⟩ := hw
  have hA := ht.idle (fun _ hg => he _ (List.mem_append_left _ hg))
  have hB : Waiting d k (send (A.foldl send p) (none,e))
      (suffixHeight u (B ++ (none,true) :: C)) x r (x+1) := hA.raise e
  have hC := hB.idle (fun _ hg => he _ (List.mem_append_right _ hg))
  rw [List.foldl_append,List.foldl_cons,List.foldl_append,List.foldl_cons]
  exact carries_word C hd (hC.valid.extra true) hC.jump

end Competition

end TetrominoDeposition.Cell
