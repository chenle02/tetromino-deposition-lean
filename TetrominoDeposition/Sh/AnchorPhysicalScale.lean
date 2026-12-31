/-
Le Chen. II of P:sh-paths. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.PhysicalScale.Supply
public import TetrominoDeposition.Sh.PhysicalScale.Drop
public import TetrominoDeposition.Sh.PhysicalScale.Scales

@[expose] public section

namespace TetrominoDeposition.Sh.PhysicalScale

/-- The physical scale at every common square speed, conditional on V1 and V2. -/
theorem fromVariance.{u} : FromVariance.{u} := by
  intro v1 v2 g hs
  obtain ⟨B,data⟩ := supply v1 v2 g hs
  exact choose_scale data (drop data)

end TetrominoDeposition.Sh.PhysicalScale
