/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.BlockTarget
public import TetrominoDeposition.Cell.FirstWinner
public import TetrominoDeposition.Cell.PassageSum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {s t r a : Time} {v w : Window} {side : EndFixed}
  {x y z i j q k : ℤ} {u p : ℝ}

/-- The two ends are always in physical order, also for output-first traversal. -/
def leg (n : Counts) (b : Marks) (s t : Time) (x y : ℤ) (u p : ℝ) : Prop :=
  ∃ q : ℤ, (q : WithBot ℤ) ≤ passage n b s t x y ∧ p = (q : ℝ) + u * ((x : ℝ) - y)

lemma leg.stay (hn : good n) (hst : s ≤ t) : leg n b s t x x u 0 :=
  ⟨0,by simpa using (passage_stay (b := b) (y := x) hn hst),by simp⟩

lemma leg.join {p' : ℝ} (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t)
    (h₁ : leg n b s r x y u p) (h₂ : leg n b r t y z u p') :
    leg n b s t x z u (p+p') := by
  obtain ⟨q,hq,rfl⟩ := h₁
  obtain ⟨k,hk,rfl⟩ := h₂
  refine ⟨q+k,?_,by push_cast; ring⟩
  rw [WithBot.coe_add]
  exact (add_le_add hq hk).trans (join_bound hn hsr hrt)

lemma offset_tilt (side : EndFixed) (z i : ℤ) :
    (side.start z i : ℝ) - side.finish z i = (side.start 0 i : ℝ) - side.finish 0 i := by
  cases side <;> simp [EndFixed.start,EndFixed.finish]

lemma winning_leg (hn : good n) (hd : exactDepth n) (b : Marks) (v : Window)
    (z : ℤ) (side : EndFixed) (u : ℝ) :
    let p := scores n b z v side u
    leg n b v.val.1 v.val.2 (side.start z p.2) (side.finish z p.2) u p.1 := by
  obtain ⟨q,hq,eq⟩ := (least_winner (b := b) (w := v) (z := z) (side := side) (u := u) hn hd).1
  exact ⟨q,ge_of_eq hq,by rw [offset_tilt]; exact eq.symm⟩

end TetrominoDeposition.Cell
