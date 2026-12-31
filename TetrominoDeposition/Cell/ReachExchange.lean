/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.PreviousArrival

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

abbrev canReach (n : Counts) (b : Bits) (s t : Time) (x y : ℤ) :=
  passage n (marks b) s t x y ≠ ⊥

lemma canReach.of_route {cs : List ℤ} {q : ℤ}
    (h : Route n (marks b) s y (Ioc s t) cs x q) : canReach n b s t x y := by
  rw [canReach,ne_eq,passage_bot,← not_nonempty_iff_eq_empty,not_not]
  exact ⟨q,cs,h⟩

lemma stay_reaches (hn : good n) (b : Bits) (hst : s ≤ t) (x : ℤ) :
    canReach n b s t x x := ne_bot_of_gt (WithBot.bot_lt_coe 0 |>.trans_le
      (show ((0:ℤ) : WithBot ℤ) ≤ passage n (marks b) s t x x from passage_stay hn hst))

lemma canReach.join (hn : good n) (hsr : s ≤ r) (hrt : r ≤ t)
    (h : canReach n b s r x z) (g : canReach n b r t z y) : canReach n b s t x y := by
  obtain ⟨a,ha,_⟩ := optimal_weight hn hsr h
  obtain ⟨c,hc,_⟩ := optimal_weight hn hrt g
  have he := join_bound (b:=marks b) (x:=x) (y:=y) (z:=z) hn hsr hrt
  rw [ha,hc,← WithBot.coe_add] at he
  exact ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le he)

lemma reach_cross (hn : good n) (hst : s ≤ t) (h : canReach n b s t x y)
    (hy : y < z) (hx : z ≤ x) : canReach n b s t z y ∧ canReach n b s t x z := by
  obtain ⟨p,_,cs,hp⟩ := optimal_weight hn hst h
  obtain ⟨q,_,ds,hq⟩ := optimal_weight hn hst (stay_reaches hn b hst z)
  obtain ⟨_,_,_,_,h₁,h₂,_⟩ := Exchange.exchangeStarts n (marks b) hn.1 s t hst
    y z hy cs ds x z p q hp hq hx
  exact ⟨.of_route h₁,.of_route h₂⟩

lemma reach_cross_left (hn : good n) (hst : s ≤ t) (h : canReach n b s t x y)
    (hy : z < y) (hx : x ≤ z) : canReach n b s t z y := by
  obtain ⟨p,_,cs,hp⟩ := optimal_weight hn hst h
  obtain ⟨q,_,ds,hq⟩ := optimal_weight hn hst (stay_reaches hn b hst z)
  obtain ⟨_,_,_,_,_,h₂,_⟩ := Exchange.exchangeStarts n (marks b) hn.1 s t hst
    z y hy ds cs z x q p hq hp hx
  exact .of_route h₂

end TetrominoDeposition.Cell
