/-
Le Chen. The box sum without hypotheses: `boxSum_of` applied to `slabPlaces`. Used for Chapter
14.
-/
module

public import TetrominoDeposition.Mix.BoxSumClosure
public import TetrominoDeposition.Mix.PlacesClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- The sum over old shapes, deleted layers and places of the launch, for one box and window. -/
theorem box_sum : BoxSum := boxSum_of slabPlaces

end TetrominoDeposition.Mix
