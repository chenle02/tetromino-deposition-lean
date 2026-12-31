/-
Le Chen. T:ring-sign and its coupling, with the choice of the winner from L:jar-cut. Book,
Chapter 13.
-/
module

public import TetrominoDeposition.Ring.Sign.Main
public import TetrominoDeposition.Ring.Sign.Coupling
public import TetrominoDeposition.EveryJar.Cut

@[expose] public section

namespace TetrominoDeposition.Ring

/-- One added column: the coupling of a ring and the next one. -/
theorem ringCoupling : RingCouplingTarget := Sign.coupling_of_cut EveryJar.jar_cut_choice

/-- **T:ring-sign.** -/
theorem ringSign.{u} : RingSignTarget.{u} := Sign.sign_of_cut EveryJar.jar_cut_choice

end TetrominoDeposition.Ring
