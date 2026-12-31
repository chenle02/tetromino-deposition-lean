/- Le Chen. III.2. The prescribed-bin upper estimate. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Supply

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Crossing.Slab

universe u

theorem upperBins : UpperFromInputs.{u} := by
  intro hV hJ
  exact III2.bin_estimate hV (III2.long_links hV hJ)

end TetrominoDeposition.Sh.Crossing.Slab
