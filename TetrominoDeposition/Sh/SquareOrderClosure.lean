/-
Le Chen. T:sh-order, SQ3 and SQ4 joined: P:sh-order from the estimates that its proof cites.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.SquareOrderTarget
public import TetrominoDeposition.Sh.RealAgesClosure
public import TetrominoDeposition.Sh.ColumnOrderProof

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Sh

universe u

/-- **P:sh-order** from V1, V2 and V3 of P:sh-variance and the mixed moment. The step at distance
one is the last clause of V1. -/
theorem squareJoin : SquareJoin.{u} := fun h1 h2 h3 hm =>
  columnReturn.2 (realAges h1 h2 h3 hm) h1.2

end TetrominoDeposition.Sh
