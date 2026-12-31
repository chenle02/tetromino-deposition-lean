/-
Le Chen. Proof: `incrementSupply`, `fixedMoments` and `flatSpatialFromWeights` composed.
-/
module

public import TetrominoDeposition.Cell.FlatSpatialTarget
public import TetrominoDeposition.Cell.FlatIncrementsClosure
public import TetrominoDeposition.Cell.FixedMomentsClosure
public import TetrominoDeposition.Cell.IncrementSupplyClosure

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

universe u

theorem flatSpatialFromContacts : FlatSpatialFromContacts.{u} :=
  fun α hα hpriced hpaired hrough hbond =>
    flatSpatialFromWeights α hα (fixedMoments α) (incrementSupply α hα hpriced hpaired hrough) hbond

end TetrominoDeposition.Cell
