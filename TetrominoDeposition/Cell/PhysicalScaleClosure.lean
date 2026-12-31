/-
Le Chen. Closure of stage 0 for PhysicalScale. Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Cell.PhysicalScaleCommon

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Cell

open PhysicalScale

universe u

theorem physicalScale : PhysicalScale.{u} := by
  intro α _hα v hv hpos
  exact exists_invScale_of_commonVelocity (commonVelocity_props hv) hpos

end TetrominoDeposition.Cell
