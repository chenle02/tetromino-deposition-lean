/-
Le Chen. T:sh-order, Q2 (E2 of P:sh-equilibrium). Two of its three clauses, with no hypothesis
left: U2 and the speed claims of Q1 are proved. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.AnchorShape
public import TetrominoDeposition.Sh.Equilibrium.Moment
public import TetrominoDeposition.Sh.Maxima
public import TetrominoDeposition.Sh.Scores

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- The common clocks cannot increase the mean absolute gradient difference. -/
theorem anchorContraction : AnchorContraction.{u} := Equilibrium.anchorContraction_of pathMaxima

/-- The mean absolute deviation of a gradient from its slope is bounded at every age. -/
theorem anchorBondMoment : AnchorBondMoment.{u} :=
  Equilibrium.anchorBondMoment_of pathMaxima scoreMaxima anchorSpeeds

end TetrominoDeposition.Sh
