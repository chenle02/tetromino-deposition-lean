/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.TicketBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Retention

variable {O D : ParentHistory} {n : Counts} {z : Slot} {l : List Slot}
  {r T v : Time} {i : ℤ} {w : Set Time} {u : ℝ}
  {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B R : Ω → Bits} {α β δ : unitInterval}

lemma gapOrder.ticket_count (g : gapOrder O r T l) (hn : regular n) :
    (gapTickets O r T l n).card = gapCount O r T l n := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [gapTickets,Finset.card_union_of_disjoint (g.1.disjoint hn _ _),
      ticketsAt_card,ih g.1,gapCount]

lemma gapOrder.product (g : gapOrder O r T l) (hn : regular n) (m : ThreeMarks) :
    Real.exp (-(repeats O (withMarks n m) m.2 r T l : ℝ)) =
      ∏ q ∈ gapTickets O r T l n, ticketFactor O q (markTriple q.1 m) := by
  induction l with
  | nil => simp [gapTickets,repeats]
  | cons z l ih =>
    rw [gapTickets,Finset.prod_union (g.1.disjoint hn _ _),ticketsAt_value,← ih g.1,
      repeats,Nat.cast_add,neg_add,Real.exp_add]

end TetrominoDeposition.Cell
