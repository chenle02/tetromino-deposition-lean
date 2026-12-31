/-
Le Chen. T:sh-order, I12a. B1 of P:sh-bar-exchange. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightIntegralsProofPrice
public import TetrominoDeposition.Sh.UprightIntegralsProofMeeting

@[expose] public section

namespace TetrominoDeposition.Sh

/-- Price, the two finite representations of its mass, and the count
of insertions at every positive horizon. -/
theorem uprightIntegrals.{u} : UprightIntegrals.{u} where
  price := Upright.Integrals.price
  mass := Upright.Integrals.mass
  meeting := Upright.Integrals.meeting

end TetrominoDeposition.Sh
