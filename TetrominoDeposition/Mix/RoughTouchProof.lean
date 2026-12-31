/- Le Chen. Closed: the tests of the levels and the sum over the
change of colour give E:mix-22 in both forms, and step 5 follows. Book, Chapter 19, L:mix-a14 and
L:mix-n-g02. -/
module

public import TetrominoDeposition.Mix.FailedAssembly
public import TetrominoDeposition.Mix.LevelTestsProof

@[expose] public section

namespace TetrominoDeposition.Mix

/-- E:mix-22 at the change of colour, from the spatial test. -/
theorem failedTouchSupply.{v} : FailedTouchSupply.{v} :=
  (failedTouch_supply levelTests_of_range).1

/-- E:mix-22 with offsets, from the spatial test. -/
theorem failedTouchOffsetSupply.{v} : FailedTouchOffsetSupply.{v} :=
  (failedTouch_supply levelTests_of_range).2

/-- Step 5: the failed waits cost little, from the time near a tie and the spatial test. -/
theorem roughTouchSupply.{v} : RoughTouchSupply.{v} := rough_supply failedTouchSupply

end TetrominoDeposition.Mix
