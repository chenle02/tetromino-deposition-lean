/-
Le Chen. ConeModulus (`Geo.ConeModulus`, GeoConeTarget): the two clauses put together. The clause
for the starts follows from the one for the ends by a half turn of the weights.
-/
module

public import TetrominoDeposition.Goe.GeoConeProof
public import TetrominoDeposition.Goe.GeoConeStarts

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Goe

/-- **The modulus in a cone**, without any premise. -/
theorem Geo.coneModulus : Geo.ConeModulus :=
  Geo.coneModulus_of_ends GeoTail.endsInCone

end TetrominoDeposition.Goe
