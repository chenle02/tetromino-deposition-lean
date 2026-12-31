/-
Le Chen. Common maximizing initial sites and the first change. Book, Chapters 13, 14 and 15.
For the comparison of competing sources, Chapter 13 credits the Hexagon preprint contributed by
Scott Armstrong. -/
module

public import TetrominoDeposition.Cell.FirstTransition

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

variable {Y V : Pair} {Z W : Board} {p : Race} {h f : Profile ℝ}
  {i j k y c : ℤ} {e : Bool} {x r s a b u δ : ℝ} {A B C D : List Letter} {z : Letter} {w v : List Launch}

def liftWord (A : List Letter) : List Launch :=
  A.map fun z => (some z.1,z.2)

lemma lift_keep (A : List Letter) : keepOrdinary (liftWord A) = A := by
  induction A with
  | nil => rfl
  | cons z A ih =>
    change z :: keepOrdinary (liftWord A) = _
    rw [ih]

lemma keep_state (p q : Race) (w : List Launch)
    (ho : p.original = q.original) (hk : p.cut = q.cut) :
    (w.foldl send p).cut = ((liftWord (keepOrdinary w)).foldl send q).cut := by
  induction w generalizing p q with
  | nil => exact hk
  | cons z w ih =>
    rcases z with ⟨_|i,e⟩
    · exact ih (send p (none,e)) q ho hk
    · exact ih (send p (some i,e)) (send q (some i,e))
        (congrArg (fun Y => act Y i e) ho)
        (by change nextCut _ _ _ _ = nextCut _ _ _ _; rw [ho,hk])

lemma ordinary_last (y : ℤ) (a : ℝ) (A : List Letter) (z : Letter) :
    ordinaryRun y a (A ++ [z]) = send (ordinaryRun y a A) (some z.1,z.2) := by
  rw [ordinaryRun,List.map_append,List.foldl_append]
  rfl

lemma cut_agrees (y : ℤ) (a : ℝ) (w : List Launch) :
    (w.foldl send (beginRace y a)).cut = (ordinaryRun y a (keepOrdinary w)).cut :=
  keep_state _ (beginRace y a) w rfl rfl

lemma change_cut (y : ℤ) (a : ℝ) (w : List Launch) (z : Letter) :
    (send (w.foldl send (beginRace y a)) (some z.1,z.2)).cut =
      (ordinaryRun y a (keepOrdinary w ++ [z])).cut := by
  have ht := cut_agrees y a (w ++ [(some z.1,z.2)])
  rw [List.foldl_append,keepOrdinary,List.filterMap_append] at ht
  exact ht

end Competition

end TetrominoDeposition.Cell
