/-
Le Chen. T:sh-order. C1 of P:sh-contacts, Chapter 20. The local failure redraw and Q6
are explicit premises. Only the common speed of Q5 is used.
-/
module

public import TetrominoDeposition.Sh.Contacts.Iterate
public import TetrominoDeposition.Sh.Cut
public import TetrominoDeposition.Sh.Maxima
public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- The moments are uniform over all separated finite lists, real offers,
integer prices,
positive durations and clock spaces. Both measurability conclusions are
included. No choice of a maximizing path is a premise. -/
theorem anchorContacts_of (redraw : AnchorRedraw.{u}) (tests : AnchorTests.{u})
    (secants : AnchorSecants.{u}) : AnchorContacts.{u} := by
  apply Contacts.of_recurrence pathMaxima scoreMaxima
  rintro (_ | k) hj
  · exact absurd hj (by decide)
  · refine ⟨1,zero_lt_one,fun ρ hρ hρ' => ?_⟩
    exact Contacts.iterate pathMaxima scoreMaxima cutLaw redraw tests secants k hρ hρ'.le

end TetrominoDeposition.Sh
