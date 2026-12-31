/- Le Chen. T:sh-order, I6. Ties, quarter prices and physical variance. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.Payment
public import TetrominoDeposition.Sh.UprightLower.Variance
public import TetrominoDeposition.Sh.UprightSpatial.SpatialProof

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

open Upright

universe u

/-- L:sh-i6. Obtain the spatial tests from the I1–I4 premises on the
same universe as the I5 contact moments. -/
theorem uprightLower (g : UprightGrowth.{u}) (s : UprightStationary.{u})
    (m : UprightMeanPower.{u}) (z : Tilts.NearZero.{u})
    (e : UprightEnvelope.{u}) (k : UprightSecants.{u}) (j : UprightContactMoments.{u}) :
    UprightLower.{u} := by
  have price := Ties.paid_prices j (barSpatialFromScales g s m z e k)
  exact ⟨Ties.identity, price, Ties.variance_of_price price⟩

theorem uprightLowerFromContacts : UprightLowerFromContacts.{u} := uprightLower

end TetrominoDeposition.Sh
