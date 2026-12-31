/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentClosure
public import TetrominoDeposition.Cell.OptimalMove

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

/-- The two extreme tie conventions only compare earlier endpoints. -/
def extremeEnds (stay : Bool) (R : Bits) (x y : ℤ) :=
  stay = false → (R = (fun _ => true) → x ≤ y) ∧ (R = (fun _ => false) → y ≤ x)

lemma extreme_step (hn : good n) (hc : Legal b C) (hw : BddAbove w)
    (p : ℤ × ℕ) (hit : stay = false →
      (R p = true → c ≤ e) ∧ (R p = false → e ≤ c))
    (h : extremeEnds stay R x (selected n C w (y+c)).2.1) :
    extremeEnds stay R x (selected n C w (y+e)).2.1 := by
  intro hs
  have hm := (parentPaths n hn b C hc w hw).2.2.1
  constructor
  · intro hr
    have hj := (hit hs).1 (by rw [hr])
    exact ((h hs).1 hr).trans (hm (show y+c ≤ y+e by omega))
  · intro hr
    have hj := (hit hs).2 (by rw [hr])
    exact (hm (show y+e ≤ y+c by omega)).trans ((h hs).2 hr)

lemma winning_child {f : Profile ℝ} {i : ℤ} {p : ℤ × ℕ} {q : List ℤ × ℤ × ℤ}
    (hr : Ranked g f i stay (R p)) (hc : c ∈ readers g)
    (hbound : offer h q ≤ f c)
    (he : offer h (extend g 0 c q) = realStep g 0 f) :
    offer h q = f c ∧ (stay = false →
      (R p = true → c ≤ i) ∧ (R p = false → i ≤ c)) := by
  obtain ⟨hb,ht⟩ := hr.2.2 c hc
  rw [←hr.2.1,offer_extend] at he
  have hs : moveScore g f c = moveScore g f i :=
    le_antisymm hb (he.ge.trans (add_le_add_left hbound _))
  refine ⟨?_,ht hs⟩
  rw [←hs,moveScore] at he
  exact add_right_cancel he

end TetrominoDeposition.Cell
