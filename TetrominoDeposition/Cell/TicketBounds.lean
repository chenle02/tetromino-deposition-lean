/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.GapTickets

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

lemma gapOrder.ticket_bound (g : gapOrder O r T l) (hn : regular n)
    {q : Ticket} (hq : q ∈ gapTickets O r T l n) :
    q.1.2 < n q.1.1 (lastVisit O r T l) := by
  induction l with
  | nil => simp [gapTickets] at hq
  | cons z l ih =>
    rw [gapTickets,Finset.mem_union] at hq
    rcases hq with hq|hq
    · obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
      exact (Finset.mem_Ico.mp hk).2
    exact (ih g.1 hq).trans_le ((hn _).2.1 g.2.le)

lemma gapOrder.distinct (g : gapOrder O r T l) (hn : regular n) (z : Slot) (v : Time)
    {q q' : Ticket} (hq : q ∈ ticketsAt n z (lastVisit O r T l) v)
    (hq' : q' ∈ gapTickets O r T l n) : q.1 ≠ q'.1 := by
  have hu := g.ticket_bound hn hq'
  obtain ⟨k,hk,rfl⟩ := Finset.mem_image.mp hq
  intro he
  rw [← he] at hu
  exact hu.not_ge (Finset.mem_Ico.mp hk).1

lemma gapOrder.disjoint (g : gapOrder O r T l) (hn : regular n) (z : Slot) (v : Time) :
    Disjoint (ticketsAt n z (lastVisit O r T l) v) (gapTickets O r T l n) :=
  Finset.disjoint_left.mpr fun _ hx hy => g.distinct hn _ _ hx hy rfl

lemma gapOrder.injective (g : gapOrder O r T l) (hn : regular n) :
    InjOn Prod.fst (gapTickets O r T l n : Set Ticket) := by
  induction l with
  | nil => simp [gapTickets]
  | cons z l ih =>
    intro q hq q' hq' he
    simp only [Finset.mem_coe,gapTickets,Finset.mem_union] at hq hq'
    rcases hq with hq|hq <;> rcases hq' with hq'|hq'
    · obtain ⟨a,_,rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨b,_,rfl⟩ := Finset.mem_image.mp hq'
      exact Prod.ext he rfl
    · exact (g.1.distinct hn _ _ hq hq' he).elim
    · exact (g.1.distinct hn _ _ hq' hq he.symm).elim
    · exact ih g.1 hq hq' he

end TetrominoDeposition.Cell
