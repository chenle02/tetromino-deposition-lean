/-
Le Chen. One velocity and one inverse scale for all clock spaces. Book, Chapters 15 and 16.
Statement.
-/
module

public import TetrominoDeposition.Cell.CommonScaleTarget
public import TetrominoDeposition.Cell.PhysicalScaleClosure
public import TetrominoDeposition.Speed.StrictSpeedClosure

@[expose] public section

namespace TetrominoDeposition.Cell

universe u

/-- The common velocity, its strict gain (A01) and its inverse scale, for one pair v, B at each
fixed positive fraction. -/
theorem commonScale : CommonScale.{u} := by
  intro α hα
  obtain ⟨v, hv⟩ := PhysicalScale.exists_commonVelocityOn.{u} α
  have hs : StrictSpeedGain v := Speed.strictSpeedGainSupply.{u} α hα v hv
  obtain ⟨B, hB⟩ := physicalScale.{u} α hα v hv hs
  exact ⟨v, B, hv, hs, hB⟩

end TetrominoDeposition.Cell
