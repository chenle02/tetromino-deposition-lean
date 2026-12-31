/-
Le Chen. T:sh-order, P:sh-bar-count IV.1, BAR2 I10f local. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightLocalProofAssociation
public import TetrominoDeposition.Sh.UprightLocalProofFailure

@[expose] public section

namespace TetrominoDeposition.Sh

open Upright.LocalBox

/-- Association on clocks, local box laws, and failure of unrestricted
loss to be measurable on the smaller box even up to completion. -/
theorem uprightLocal.{u} : UprightLocal.{u} where
  association := associated
  boxes _ := Upright.LocalBox.boxes
  loss paths _ _ hs hg := Upright.LocalBox.loss paths hs hg

end TetrominoDeposition.Sh
