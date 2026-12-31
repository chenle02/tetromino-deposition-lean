/-
Le Chen. Proof: four finished pieces composed.
-/
module

public import TetrominoDeposition.Cell.RoughClosureTarget
public import TetrominoDeposition.Cell.RedrawUse
public import TetrominoDeposition.Cell.SpatialTests
public import TetrominoDeposition.Cell.RedrawClosure
public import TetrominoDeposition.Cell.RangeCoverClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe u

theorem roughFromCover : RoughFromCover.{u} := fun α hα h =>
  roughContacts_of_cost α (bondTests_of_cover α h)
    (Competition.redrawCost_of_range α (rangeFromCover α hα h))

end TetrominoDeposition.Cell
