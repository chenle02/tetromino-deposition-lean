/-
Le Chen. T:sh-order, P:sh-count A2 from V2 of P:sh-variance. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorInverseTarget
public import TetrominoDeposition.Sh.CutMass.Addition.PartsTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition

universe u

/-- The inverse-scale theorem supplies A2 at the same clock universe. The conclusion is the full
free-time estimate. -/
def FreeTimesFromScale : Prop := AnchorInverseScale.{u} → FreeTimes.{u}

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Addition
