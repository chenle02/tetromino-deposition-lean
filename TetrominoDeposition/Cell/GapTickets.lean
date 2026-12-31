/-
Le Chen. Repeated launches on the chosen path and a common ancestor. Book, Chapters 13, 14 and
15. Physical units, fixed positive sticky fraction. For the changes to the acceleration and
assigned gaps.
-/
module

public import TetrominoDeposition.Cell.GapOrder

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

/-- A discarded slot paired with the ordinary slot to match. -/
abbrev Ticket := Slot × Slot
abbrev MarkTriple := (Bool × Bool) × Bool

def markTriple (z : Slot) (m : ThreeMarks) : MarkTriple :=
  ((m.1.1 z,m.1.2 z),m.2 z)

def matchFactor (e d : Bool) (b : MarkTriple) : ℝ :=
  if b.1.1 = e ∧ b.1.2 = d ∧ b.2 = true then Real.exp (-1) else 1

def ticketFactor (O : ParentHistory) (q : Ticket) :=
  matchFactor (O.1.2 q.2) (O.2 q.2)

def withMarks (n : Counts) (m : ThreeMarks) : ParentHistory := ((n,m.1.1),m.1.2)

def ticketAt (z : Slot) (k : ℕ) : Ticket := ((z.1,k),z)

def ticketsAt (n : Counts) (z : Slot) (a b : Time) : Finset Ticket :=
  (Finset.Ico (n z.1 a) (n z.1 b)).image (ticketAt z)

lemma ticket_inj (z : Slot) : Injective (ticketAt z) :=
  fun _ _ e => congrArg (fun q : Ticket => q.1.2) e

lemma ticketsAt_card (n : Counts) (z : Slot) (a b : Time) :
    (ticketsAt n z a b).card = n z.1 b - n z.1 a := by
  rw [ticketsAt,Finset.card_image_of_injective _ (ticket_inj z),Nat.card_Ico]

lemma ticketsAt_value (O : ParentHistory) (n : Counts) (z : Slot) (a b : Time) (m : ThreeMarks) :
    ∏ q ∈ ticketsAt n z a b, ticketFactor O q (markTriple q.1 m) =
      Real.exp (-(repeatsAt O (withMarks n m) m.2 z a b : ℝ)) := by
  rw [ticketsAt,Finset.prod_image (ticket_inj z).injOn]
  let p := fun j => m.1.1 (z.1,j) = O.1.2 z ∧ m.1.2 (z.1,j) = O.2 z ∧ m.2 (z.1,j) = true
  let I := Finset.Ico (n z.1 a) (n z.1 b)
  change (∏ k ∈ I, if p k then Real.exp (-1) else (1:ℝ)) = Real.exp (-((I.filter p).card : ℝ))
  rw [← Finset.prod_filter p (fun _ => Real.exp (-1)),Finset.prod_const,
    ← Real.exp_natCast_mul]
  ring_nf

def gapTickets (O : ParentHistory) (r T : Time) : List Slot → Counts → Finset Ticket
  | [], _ => ∅
  | z::l, n => ticketsAt n z (lastVisit O r T l) (stamp O.1.1 T z) ∪ gapTickets O r T l n

end TetrominoDeposition.Cell
