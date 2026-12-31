/-
Le Chen. Statement only: the remaining inputs of `UniformSlabTests`, the
spatial test and the motion test of unit A4.
-/
module

public import TetrominoDeposition.Mix.SlabTestsTarget
public import TetrominoDeposition.Mix.CoverMotionTarget

@[expose] public section

namespace TetrominoDeposition.Mix

/-- The local tests for unit B1 from the two uniform tests of A4. The spatial test is needed at
slope one with a small allowance: `UniformRange` has slope two at every scale. The bounds for the
subintervals (`RedrawBound`) and for the straight scores (`uniformScore`) are proved and are not
inputs. -/
def SlabTestsSupply.{v} : Prop :=
  UniformSpatialSlope.{v} → UniformMotionCover.{v} → UniformSlabTests.{v}

end TetrominoDeposition.Mix
