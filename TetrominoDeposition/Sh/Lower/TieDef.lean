/-
Le Chen. T:sh-order. The event charged after deleting a switch. Book, Chapter 20,
E:sh-contacts-13.
-/
module

public import TetrominoDeposition.Sh.Contacts.Prefix
public import TetrominoDeposition.Cell.PricesWaitTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Lower

open Graphical

/-- The original price and cut are retained. The tolerance absorbs the
unit difference of arrival scores and the actual continuation difference. -/
def lineTie (m : Counts) (t s : Time) (n : ℕ) (a : ℤ) (Δ : Time) : Prop :=
  ∃ i : ℤ, Contacts.opposite (Contacts.priced m t s [(0,0)] [(n,0)] a i)
      (Contacts.priced m t s [(0,0)] [(n,0)] a (i+1)) ∧
    Cell.fieldOf m full ∈ Cell.Competition.launchAt s Δ i ∧
    Contacts.Contact m t s [(0,0)] [(n,0)] a
      (1 + |Contacts.continuation m s (i+1) - Contacts.continuation m s i|)

end TetrominoDeposition.Sh.Lower
