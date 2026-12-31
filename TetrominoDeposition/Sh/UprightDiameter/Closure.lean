/-
Le Chen. I10h IV.3 of P:sh-bar-count. Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightDiameter.BinsClosure
public import TetrominoDeposition.Sh.UprightDiameter.GainClosure
public import TetrominoDeposition.Sh.UprightDiameter.Reduction

@[expose] public section

namespace TetrominoDeposition.Sh

open Upright.Priced

universe u

theorem uprightDiameter : UprightDiameter.{u} :=
  fromParts transport binsFromTails ordinaryFromIntervals gainFromForce diameterFromPanels

end TetrominoDeposition.Sh
