/-
Le Chen. Two extra launches following a shared optimum. Book, Chapters 13, 14 and 15. Chapter 13 of
the book credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.VacancyJump

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {w v : List Launch}

lemma available_gain (hd : 0 ≤ δ) (g : Optimal p (readRow (i,e) (suffixHeight u v)) x (x+δ))
    (hc : contact p i e (suffixHeight u v) x δ)
    (hw : room (send p (some i,e)).cut v) :
    let q := send p (some i,e)
    ∃ d : Bool, decides x (x+δ) d ∧ Carries d (v.foldl send q) (fun j => u*(j:ℝ)) x (x+δ) := by
  let q := send p (some i,e)
  let j := 2*p.cut+1-i
  obtain ⟨_,_,hj,s,hs,_,_,hl,hr⟩ := hc
  rcases eq_or_lt_of_le hd with h|h
  · obtain ⟨hk,he⟩ := hl h.symm
    have wd : decides x (x+δ) false := by change x = x+δ; rw [← h,add_zero]
    refine ⟨false,wd,launch_gain (k:=q.cut) ?_ wd hw⟩
    refine ⟨rfl,g.step,?_,?_⟩
    · change paid q.original.left (suffixHeight u v) (q.cut+0) = (x:Value)
      rw [add_zero,show q.cut = j from hk]
      exact hj.1
    · change (x:Value) ≤ q.enlarged.right (q.cut+1) + (suffixHeight u v (q.cut+0) : Value)
      rw [add_zero,show q.cut = j from hk,show x = s + suffixHeight u v j from hs,
        WithBot.coe_add]
      exact add_le_add he le_rfl
  · obtain ⟨hk,he⟩ := hr h
    have wd : decides x (x+δ) true := lt_add_of_pos_right _ h
    refine ⟨true,wd,launch_gain (k:=q.cut) ?_ wd hw⟩
    refine ⟨rfl,g.step,?_,?_⟩
    · change paid q.original.right (suffixHeight u v) (q.cut+1) = ((x+δ:ℝ):Value)
      rw [show q.cut = j-1 from hk,sub_add_cancel]
      exact hj.2
    · change (x:Value) ≤ q.enlarged.left (q.cut+1) + (suffixHeight u v (q.cut+1) : Value)
      rw [show q.cut = j-1 from hk,sub_add_cancel,show x = s + suffixHeight u v j from hs,
        WithBot.coe_add]
      exact add_le_add he le_rfl

end Competition

end TetrominoDeposition.Cell
