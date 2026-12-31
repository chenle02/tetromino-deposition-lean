/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofAssembly
public import TetrominoDeposition.Sh.Swap.Selection.Closure

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Swap

/-- J3 at every universe, conditional on B4, X1b and the matching supply. -/
theorem fromSupplier.{u} : FromSupplier.{u} :=
  Supply.assembly Supply.oneCopy Supply.twoCopies Supply.selection

end TetrominoDeposition.Sh.Swap
