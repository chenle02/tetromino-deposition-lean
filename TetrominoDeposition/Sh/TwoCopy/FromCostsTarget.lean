/-
Le Chen. T:sh-order, W1–W3, the shell input (TwoCopyShells). Book, Chapters 16 and 20
P:tt-shells. Statement only.
-/
module

public import TetrominoDeposition.Sh.SquareMatchTarget
public import TetrominoDeposition.Sh.AnchorSlabCostsTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.TwoCopy

universe u

/-- The square III.3 slab estimate supplies IV.2 for two copies after all exchanges, in the form. -/
def FromCosts : Prop := AnchorSlabCosts.{u} → SquareMatch.TwoCopyShells.{u}

end TetrominoDeposition.Sh.TwoCopy
