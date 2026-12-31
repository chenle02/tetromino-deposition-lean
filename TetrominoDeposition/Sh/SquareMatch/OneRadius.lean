/- Le Chen. SQ2 W-B and the final application of W-C. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Geometry
public import TetrominoDeposition.Sh.SquareMatch.Assembly
public import TetrominoDeposition.Sh.SquareMatch.ClockSpace

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.SquareMatch

universe u

/-- D3 supplies the eight changes. One joint success event works for
all admitted fillings, every assignment and both classes. -/
theorem oneRadius : OneRadius.{u} := Join.one_of Join.geometry

/-- W-A supplies the clocks and W-B uses D3 from the same inputs.
The remaining hypotheses are precisely the eight fields of Inputs. -/
theorem fromInputs : FromInputs.{u} :=
  fun i => assembly i clockSpace oneRadius

end TetrominoDeposition.Sh.SquareMatch
