/- Le Chen. I6. Adapted from Sh/Lower/TieDef. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Prefix
public import TetrominoDeposition.Cell.PricesWaitTests

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical

/-- The original price and cut are retained. The tolerance absorbs the
gap of 3/4 of arrival scores and the actual continuation difference. -/
def lineTie (m : Counts) (t s : Time) (n : ℕ) (a : ℤ) (Δ : Time) : Prop :=
  ∃ i : ℤ, Contacts.Opposite (Contacts.priced m t s [(0,0)] [(n,0)] a i)
      (Contacts.priced m t s [(0,0)] [(n,0)] a (i+1)) ∧
    Cell.fieldOf m full ∈ Cell.Competition.launchAt s Δ i ∧
    Contacts.Contact m t s [(0,0)] [(n,0)] a
      (1 + |continuation m s (i+1) - continuation m s i|)

end TetrominoDeposition.Sh.Upright.Ties
