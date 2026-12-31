/-
Le Chen. III.2, the two reductions to the square inverse scale and the short-join
estimate. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.PartsTarget
public import TetrominoDeposition.Sh.AnchorInverseTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Crossing.Slab

universe u

/-- The uniform tilted estimate on the anchor clocks, given V2 and III.1. -/
def TiltFromInputs : Prop :=
  AnchorInverseScale.{u} → ShortJoin.{u} → TiltBound.{u}

/-- The prescribed-bin estimate on the anchor clocks, given V2 and III.1. -/
def UpperFromInputs : Prop :=
  AnchorInverseScale.{u} → ShortJoin.{u} → UpperBins.{u}

end TetrominoDeposition.Sh.Crossing.Slab
