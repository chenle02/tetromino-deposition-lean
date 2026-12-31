/-
Le Chen. III.3 with common constants before the clocks. Book, Chapter 20. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorSlabCostsTarget
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.PartsTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Crossing.Slab

universe u

/-- Supply using exactly the three hypotheses. -/
def CostsFromInputs : Prop :=
  ShortJoin.{u} → TiltBound.{u} → UpperBins.{u} → AnchorSlabCosts.{u}

end TetrominoDeposition.Sh.Crossing.Slab
