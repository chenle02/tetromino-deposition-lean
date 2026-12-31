/-
Le Chen. Closure: the recursion for the time near a tie, and E:mix-5,
from the local tests of A4 and the supply of good changes of A6.
-/
module

public import TetrominoDeposition.Mix.TouchSurgery
public import TetrominoDeposition.Mix.SlabTestsProof
public import TetrominoDeposition.Mix.FailedTestsProof
public import TetrominoDeposition.Mix.RoughTouchProof

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

universe v

/-- `UniformTouchRecursion` from the three tests of A4 and the good changes. -/
theorem touch_recursion_of_tests (hs : UniformSpatialSlope.{v}) (hm : UniformMotionCover.{v})
    (hr : UniformRange.{v}) (hg : UniformGoodChange.{v}) : UniformTouchRecursion.{v} :=
  touch_recursion (slabTests_supply hs hm) hg (failedTestsSupply (failedTouchOffsetSupply hr))

/-- `UniformTouchTime` from the same inputs. -/
theorem touch_time_of_tests (hs : UniformSpatialSlope.{v}) (hm : UniformMotionCover.{v})
    (hr : UniformRange.{v}) (hg : UniformGoodChange.{v}) : UniformTouchTime.{v} :=
  time_of_recursion (touch_recursion_of_tests hs hm hr hg)

end TetrominoDeposition.Mix
