/-
Le Chen. I5, L:sh-i5 in T:sh-order. Book, Chapter 20. The bar tests use exactly the I1–I4
hypotheses.
-/
module

public import TetrominoDeposition.Sh.UprightContactMomentsClosure
public import TetrominoDeposition.Sh.UprightTestsProof

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- Contact moments at quarter prices for arbitrary separated lists. -/
theorem uprightContactsFromScales : UprightContactsFromScales.{u} :=
  uprightContactsFromScales_of Upright.barTestsFromScales

end TetrominoDeposition.Sh
