/-
Le Chen. T:sh-order, I10a. Weighted paths in P:sh-bar-count.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofOperations
public import TetrominoDeposition.Sh.UprightPathsProofEdit
public import TetrominoDeposition.Sh.UprightPathsProofListReader
public import TetrominoDeposition.Sh.UprightPathsProofTrace

@[expose] public section

namespace TetrominoDeposition.Sh

open Upright.PathProof

theorem uprightPaths.{u} : UprightPaths.{u} :=
  ⟨agreement, operations, geometry, joinReward, edit, search, maxima, extremes,
    Reader.listReader, Reader.extremeReader⟩

end TetrominoDeposition.Sh
