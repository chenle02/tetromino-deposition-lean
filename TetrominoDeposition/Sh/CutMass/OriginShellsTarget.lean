/-
Le Chen. B2–B4. Square IV.2 at a fixed origin, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.CommonShellsTarget
public import TetrominoDeposition.Sh.CutMass.SuppliesTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply

/-- Use the original-clock tests at one fixed integer origin for all
dyadic radii. The rounded centre in LocalBounds varies with the radius. -/
def OriginShellsFromCommon.{u} : Prop := CommonShells.{u} → OriginShells.{u}

end TetrominoDeposition.Sh.Cuts.Parts.Supply
