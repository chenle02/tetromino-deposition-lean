/-
Le Chen. T:sh-order, I5. Book, Chapter 20. The local estimates take the same six
hypotheses as the final implication.
-/
module

public import TetrominoDeposition.Sh.UprightContacts.Core.BadStep
public import TetrominoDeposition.Sh.UprightContacts.ReplaySupply
public import TetrominoDeposition.Sh.UprightContacts.Quarters
public import TetrominoDeposition.Sh.Cut
public import TetrominoDeposition.Sh.Maxima
public import TetrominoDeposition.Sh.Scores

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open Upright

universe u

/-- On one field, integrate and sum at integer prices, then translate the
right list for each of the four residues. -/
theorem uprightContactMoments_of (growth : UprightGrowth.{u}) (tests : BarTests.{u}) :
    UprightContactMoments.{u} := by
  apply Upright.quarters
  apply IntegerContacts.of_recurrence pathMaxima scoreMaxima
  rintro (_ | k) hj
  · exact absurd hj (by decide)
  · refine ⟨1,zero_lt_one,fun ρ hρ hρ' => ?_⟩
    exact IntegerContacts.iterate pathMaxima scoreMaxima cutLaw
      (replayEstimateSupply tests.1) tests growth k hρ hρ'.le

theorem uprightContactsFromScales_of (tests : BarTestsFromScales.{u}) :
    UprightContactsFromScales.{u} :=
  fun g s m t e c => uprightContactMoments_of g (tests g s m t e c)

end TetrominoDeposition.Sh
