/- Le Chen. I6. Replay one quarter price at integer price zero by moving the price into the
offer. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Contest
public import TetrominoDeposition.Sh.UprightContacts.ReplayDefs

@[expose] public section
noncomputable section

set_option autoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical
variable {n : ℕ}

lemma offer_sep (hn : 1 ≤ n) (a : ℤ) :
    IntegerContacts.Separated [(0,0)] [(n,price a)] := by
  refine ⟨by simp, by simp, ?_⟩
  intro x hx y hy
  obtain rfl := List.mem_singleton.mp hx
  obtain rfl := List.mem_singleton.mp hy
  change (0:ℤ) < n
  omega

lemma offer_eq (m : Counts) (t s : Time) (n : ℕ) (a i : ℤ) :
    IntegerContacts.priced m t s [(0,0)] [(n,price a)] 0 i =
      Contacts.priced m t s [(0,0)] [(n,0)] a i := by
  simp [IntegerContacts.priced, IntegerContacts.arrivalScore,
    Contacts.priced, Contacts.arrival, price]

lemma offer_opp (m : Counts) (t s : Time) (n : ℕ) (a i : ℤ) :
    IntegerContacts.opposite (IntegerContacts.priced m t s [(0,0)] [(n,price a)] 0 i)
      (IntegerContacts.priced m t s [(0,0)] [(n,price a)] 0 (i+1)) ↔
    Contacts.Opposite (Contacts.priced m t s [(0,0)] [(n,0)] a i)
      (Contacts.priced m t s [(0,0)] [(n,0)] a (i+1)) := by
  rw [offer_eq,offer_eq]
  rfl

lemma offer_contact (m : Counts) (t s : Time) (n : ℕ) (a : ℤ) (h : ℝ) :
    IntegerContacts.Contact m t s [(0,0)] [(n,price a)] 0 h ↔
      Contacts.Contact m t s [(0,0)] [(n,0)] a h := by
  simp only [IntegerContacts.Contact, Contacts.Contact, IntegerContacts.total, Contacts.total,
    offer_eq]
  rfl

end TetrominoDeposition.Sh.Upright.Ties
