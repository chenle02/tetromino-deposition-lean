/-
Le Chen. T:sh-order. The input DeviationBounds (E:sh-scales-7) of
AnchorDecayFromInputs from E1 and E3. Book, Chapter 20, with E:sh-equilibrium-U0 for the upper
bound. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorDecayTarget

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Sh.Decay

universe u

/-- E:sh-scales-7 for the flat deviation. The lower bound is the last clause of E1. The upper
bound is E:sh-equilibrium-U0 at slope zero with the gradient tail of E3. -/
def DeviationFromInputs : Prop :=
  AnchorGrowth.{u} → AnchorStrict.{u} → DeviationBounds.{u}

end TetrominoDeposition.Sh.Decay
