/-
Le Chen. I8a, Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.Positions.CountClosure

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh

/-- The position estimate uses the same local tests as I5. -/
theorem uprightPositions_of.{u} (h : Upright.BarTestsFromScales.{u}) :
    UprightPositions.{u} :=
  fun g s m t e c _ => UprightSpatial.Positions.countFromTests g (h g s m t e c)

end TetrominoDeposition.Sh
