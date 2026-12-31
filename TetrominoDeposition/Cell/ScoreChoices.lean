/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.ScoreTarget
public import TetrominoDeposition.Cell.EndpointSet

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {side : EndFixed} {w : Window}
  {z x y i q : ℤ} {u v : ℝ} {p : ℤ × ℤ}

def scoreDepth (n : Counts) (z : ℤ) (w : Window) (side : EndFixed) :=
  extent (seek side n outputs inputs w.val.1 w.val.2 z)

lemma pin_ends (side : EndFixed) (z i : ℤ) :
    side.pin (side.start z i) (side.finish z i) = z := by
  cases side <;> rfl

lemma abs_ends (side : EndFixed) (z i : ℤ) :
    |side.start z i - side.finish z i| = |i| := by
  cases side <;> simp [EndFixed.start,EndFixed.finish]

lemma bound_choice (hn : good n) (he : exactDepth n) (hp : p ∈ choices n b z w side) :
    |p.1| ≤ 4 * (scoreDepth n z w side : ℤ) ∧ |p.2| ≤ 4 * (scoreDepth n z w side : ℤ) := by
  obtain ⟨cs,h⟩ := ((passage_coe hn w.property).mp hp).1
  obtain ⟨hd,hq,hfe⟩ := route_bounds _ _ _ _ _ _ _ _ h
  have hs := (hfe side).1
  rw [pin_ends] at hs
  rw [abs_ends] at hd
  have hl : cs.length ≤ scoreDepth n z w side :=
    (he _ _ _ _ _ w.property z _).mp hs
  omega

lemma finite_choices (hn : good n) (he : exactDepth n) :
    (choices n b z w side).Finite := by
  let r := 4 * (scoreDepth n z w side : ℤ)
  have h := finite_Icc (-r) r
  apply (h.prod h).subset
  intro p hp
  obtain ⟨hd,hq⟩ := bound_choice hn he hp
  exact ⟨abs_le.mp hd, abs_le.mp hq⟩

lemma zero_choice (hn : good n) (b : Marks) (z : ℤ) (w : Window) (side : EndFixed) :
    ∃ q : ℤ, (0,q) ∈ choices n b z w side ∧ 0 ≤ q := by
  have h := passage_stay (b := b) (y := z) hn w.property
  obtain ⟨q,hq⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_gt ((WithBot.bot_lt_coe (0 : ℤ)).trans_le h))
  rw [← hq,← WithBot.coe_zero,WithBot.coe_le_coe] at h
  refine ⟨q,?_,h⟩
  cases side <;> simpa [choices,EndFixed.start,EndFixed.finish] using hq.symm

end TetrominoDeposition.Cell
