/-
Le Chen. B2–B4. Square III.3 to A1, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorSlabCostsTarget
public import TetrominoDeposition.Sh.CutMass.SuppliesTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply

/-- The free-end motion estimate on the ordinary square clocks from
the one-slab cost inequalities with the physical supporting slopes. -/
def FreeMotionFromCosts.{u} : Prop := AnchorSlabCosts.{u} → FreeMotion.{u}

end TetrominoDeposition.Sh.Cuts.Parts.Supply
