/- D1. First input. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Dual.Transfer

@[expose] public section

namespace TetrominoDeposition.Sh.Crossing

/-- A1, the two estimates used in D1, for every permitted continuation. -/
theorem dualBounds.{u} : Parts.DualBounds.{u} := by
  intro g S hg hS Ω _ P _ N hN Q Φ q hΦ
  exact DualTransfer.estimates (anchorStanding hg hS hN) hΦ

end TetrominoDeposition.Sh.Crossing
