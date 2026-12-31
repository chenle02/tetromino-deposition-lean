/-
Le Chen. L:power-median for all positive fractions with one set
of constants, from the two statements of part A. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Mix.MedianRanges
public import TetrominoDeposition.Mix.MedianMove
public import TetrominoDeposition.Mix.MedianRamp
public import TetrominoDeposition.Mix.MedianEnergy
public import TetrominoDeposition.Mix.MedianEnd

@[expose] public section

namespace TetrominoDeposition.Mix

universe v

/-- L:power-ramp and L:power-ramp-change from part A. -/
theorem ramps_of_parts (hm : UniformMany.{0}) (hj : UniformJoin.{0}) : UniformRamps.{v} :=
  ramps_of_resample (resample_of_ranges (ranges_of_many hm) hj)

/-- L:power-median from part A. -/
theorem median_of_parts (hm : UniformMany.{0}) (hj : UniformJoin.{0}) : UniformMedian.{v} :=
  median_of_choices (choices_of_ramps (ranges_of_many hm) (ramps_of_parts hm hj))

end TetrominoDeposition.Mix
