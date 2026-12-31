/-
Le Chen. Two extra launches following a shared optimum. Book, Chapters 13, 14 and 15. Chapter 13 of
the book credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WinningSide

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {w v : List Launch}

def Carries (d : Bool) (p : Race) (h : Profile ℝ) (x r : ℝ) : Prop :=
  ∃ j, paid (chooseBoard d p.original) h j = (chosenValue d x r : Value) ∧
    ((x+1:ℝ):Value) ≤ chooseBoard (!d) p.enlarged (j+lane d) + (h j : Value)

variable {d : Bool}

lemma Carries.extra (g : Carries d p h x r) (e : Bool) :
    Carries d (send p (none,e)) h x r := by
  obtain ⟨j,hj,he⟩ := g
  refine ⟨j,hj,he.trans (add_le_add ?_ le_rfl)⟩
  cases d <;> exact spread_floor _ _ _ _

lemma chosen_act (d : Bool) (Y : Pair) (i : ℤ) (e : Bool) :
    chooseBoard d (act Y i e) = spread (chooseBoard d Y) i e := by
  cases d <;> rfl

lemma Carries.step (g : Optimal p (readRow (i,e) h) x r) (hc : Carries d p (readRow (i,e) h) x r)
    (hd : decides x r d) : Carries d (send p (some i,e)) h x r := by
  obtain ⟨j,hj,ht⟩ := hc
  obtain ⟨l,hl,he⟩ := walk_both (chooseBoard d p.original) (chooseBoard (!d) p.enlarged)
    i (imageSite p.cut i) j (lane d) e h (fun e => e ▸ g.moves hd hj)
  refine ⟨l,le_antisymm ((g.step.chosen d).2 ⟨l,rfl⟩) ?_,?_⟩
  · change _ ≤ paid (chooseBoard d (act p.original i e)) h l
    rw [chosen_act]
    exact hj.symm.trans_le hl
  · change _ ≤ chooseBoard (!d) (act p.enlarged (imageSite p.cut i) e) _ + _
    rw [chosen_act]
    exact ht.trans he

lemma carries_word (w : List Launch) (hd : decides x r d)
    (g : Optimal p (suffixHeight u w) x r) (hc : Carries d p (suffixHeight u w) x r) :
    Carries d (w.foldl send p) (fun j => u*(j:ℝ)) x r := by
  induction w generalizing p with
  | nil => exact hc
  | cons z w ih =>
    rcases z with ⟨_|i,e⟩
    · exact ih (g.extra e) (hc.extra e)
    · change Optimal p (readRow (i,e) (suffixHeight u w)) x r at g
      exact ih g.step (Carries.step g hc hd)

end Competition

end TetrominoDeposition.Cell
