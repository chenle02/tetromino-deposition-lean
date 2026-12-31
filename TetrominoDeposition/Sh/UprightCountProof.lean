/-
Le Chen. T:sh-order, I11d. A4 of P:sh-bar-count. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCountProofTransfer

@[expose] public section

namespace TetrominoDeposition.Sh

/-- The normalized payment is additive at cuts. The proof uses this
identity directly and reads the common insertion rules at each centre. -/
theorem uprightCount.{u} : UprightCount.{u} := by
  intro _paths S g hs _hv read _hr hker hshare
  exact Upright.Counting.estimate hs hker hshare

end TetrominoDeposition.Sh
