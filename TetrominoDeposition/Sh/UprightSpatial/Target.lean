/- Le Chen. T:sh-order, I5. Spatial tests for upright free continuations. Book, Chapter 20.
Statement only. -/
module

public import TetrominoDeposition.Sh.UprightContacts.LocalTests

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright

/-- First clause of BarTestsFromScales, with the same six inputs from I1–I4. -/
def BarSpatialFromScales.{u} : Prop :=
  UprightGrowth.{u} → UprightStationary.{u} → UprightMeanPower.{u} → Tilts.NearZero.{u} →
    UprightEnvelope.{u} → UprightSecants.{u} → BarSpatial.{u}

end TetrominoDeposition.Sh.Upright
