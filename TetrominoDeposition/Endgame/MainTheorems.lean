/-
Le Chen. T:tt-order and T:rc-powers without hypotheses: the
closing theorems at the price identity (X02), which is a theorem. Book, Chapters 16 and 17.
-/
module

public import TetrominoDeposition.Endgame.IntegrationClosure
public import TetrominoDeposition.Exchange.PriceIdentity.MeckeJumpClose

@[expose] public section
noncomputable section

namespace TetrominoDeposition

/-- T:tt-order. At every positive fraction of E the variance of the flat height at the origin is
of order t^(2/3), on every marked clock space in `Type`. -/
theorem tt_order (α : unitInterval) (hα : 0 < (α:ℝ)) : Endgame.TtOrderAt.{0} α :=
  Endgame.Integration.order Exchange.priceIdentitySupply α hα

/-- T:rc-powers. The powers of the crossover on the ring, on clock spaces in `Type`. -/
theorem rc_powers : Ring.Crossover.{0} :=
  Endgame.Integration.crossover Exchange.priceIdentitySupply

end TetrominoDeposition
