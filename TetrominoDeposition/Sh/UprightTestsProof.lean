/-
Le Chen. T:sh-order, I5. The local tests of the bar. Book, Chapter 20. The join of the
four parts.
-/
module

public import TetrominoDeposition.Sh.UprightSpatial.SpatialProof
public import TetrominoDeposition.Sh.UprightSegment.Proof
public import TetrominoDeposition.Sh.UprightRate.Proof
public import TetrominoDeposition.Sh.UprightConnection.Proof

@[expose] public section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright

universe u

/-- **The local tests of I5**, from I1 to I4. The segment tests use the spatial ones, and the
rate, the return and the connections use the segment tests. -/
theorem barTestsFromScales : BarTestsFromScales.{u} := by
  intro g s m z e k
  have hs := barSpatialFromScales g s m z e k
  have hp := barSegment g z hs
  exact ⟨hs,hp,barRateReturn g hp,barConnection g hp⟩

end TetrominoDeposition.Sh.Upright
