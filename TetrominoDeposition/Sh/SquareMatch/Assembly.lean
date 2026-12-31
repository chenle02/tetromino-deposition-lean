/- Le Chen. From a single radius to the input of the exchange. -/
module

public import TetrominoDeposition.Sh.SquareMatch.Assembly.Closure

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.SquareMatch

universe u

/-- Choose the constants before the size, cuts and lists, and obtain the
matching input with the unnormalized mass on the pair of bulk cuts. -/
theorem assembly : Assembly.{u} := Build.assembly_of Build.geometry

end TetrominoDeposition.Sh.SquareMatch
