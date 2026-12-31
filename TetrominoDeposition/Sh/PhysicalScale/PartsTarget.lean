/-
Le Chen. T:sh-order, II. The physical scale from V1 and V2. Book, Chapter 20. Statement
only.
-/
module

public import TetrominoDeposition.Sh.AnchorPhysicalScaleTarget
public import TetrominoDeposition.Sh.AnchorSpatialMomentsTarget

@[expose] public section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.PhysicalScale

/-- V1 and V2 supply the two inputs. Q11 derives V3 from these
and the speed theorem. The strict drop belongs to this implication. -/
def FromVariance.{u} : Prop :=
  AnchorSpatialMoments.{u} → AnchorInverseScale.{u} → AnchorPhysicalScale.{u}

end TetrominoDeposition.Sh.PhysicalScale
