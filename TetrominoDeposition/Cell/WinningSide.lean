/-
Le Chen. Two extra launches following a shared optimum. Book, Chapters 13, 14 and 15. Chapter 13 of
the book credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.WitnessWalk

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {w v : List Launch}

/-- The right side is used only at a strict price advantage. -/
def chooseBoard (right : Bool) (Y : Pair) : Board := if right then Y.right else Y.left

def lane (right : Bool) : ℤ := if right then 1 else 0

def chosenValue (right : Bool) (x r : ℝ) := if right then r else x

def decides (x r : ℝ) (right : Bool) : Prop := if right then x < r else x = r

structure Optimal (p : Race) (h : Profile ℝ) (x r : ℝ) : Prop where
  order : Aligned p.original p.enlarged p.cut
  left : evaluates p.original.left h x
  right : evaluates p.original.right h r

lemma Optimal.step (g : Optimal p (readRow (i,e) h) x r) :
    Optimal (send p (some i,e)) h x r :=
  ⟨aligned_send _ g.order _,evaluate_spread i e g.left,evaluate_spread i e g.right⟩

lemma Optimal.extra (g : Optimal p h x r) (e : Bool) :
    Optimal (send p (none,e)) h x r :=
  ⟨aligned_send _ g.order _,g.left,g.right⟩

lemma Optimal.chosen (g : Optimal p h x r) (d : Bool) :
    evaluates (chooseBoard d p.original) h (chosenValue d x r) := by
  cases d
  · exact g.left
  · exact g.right

lemma Optimal.moves {d : Bool} (g : Optimal p h x r) (hd : decides x r d)
    (hg : paid (chooseBoard d p.original) h j = (chosenValue d x r : Value)) :
    imageSite p.cut j = j+lane d := by
  cases d with
  | false =>
    change x = r at hd
    subst r
    change p.original.left j + (h j : Value) = (x : Value) at hg
    have hl : p.original.left j ≠ ⊥ := by
      intro he
      simp [he] at hg
    have hs : j ≤ p.cut := by
      apply le_of_not_gt
      intro e
      have hc := (g.order.2 j e).1.resolve_left hl
      have ht := (WithBot.add_lt_add_iff_right (by simp : (h j : Value) ≠ ⊥)).mpr hc
      exact (not_lt_of_ge (g.right.2 ⟨j,rfl⟩)) (hg.symm.trans_lt ht)
    simp [imageSite,hs,lane]
  | true =>
    change x < r at hd
    change p.original.right j + (h j : Value) = (r : Value) at hg
    have hs : ¬ j ≤ p.cut := by
      intro e
      have ht := hg.symm.trans_le ((add_le_add (g.order.1 j e).1 (le_refl (h j : Value))).trans
        (g.left.2 ⟨j,rfl⟩))
      exact hd.not_ge (WithBot.coe_le_coe.mp ht)
    simp [imageSite,hs,lane]

end Competition

end TetrominoDeposition.Cell
