/-
Le Chen. Allowances and travel on the grid grouped by parent. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripGridGeometry
public import TetrominoDeposition.Cell.StripGridPieces
public import TetrominoDeposition.Cell.StripPathClosure

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

open StripGrid

/-- Supply the allowance witnesses from the actual maximizing word. -/
theorem stripGrid : StripGrid := by
  intro N b T s p n W v a u ν C A R S w w₀ l hw hW hT hl hp hc E he
  obtain ⟨x,k,ho,hv⟩ := stripPath N b T s (p*n) u l hT hl hp
  obtain ⟨d,hs,hd⟩ := pieces hc ho
  refine grouped hw hW (gridSet N (marks b) T ν s x k)
    (gridPoint T ν s x) d E hs hd ?_
  intro h i z hz
  exact hv _ (index_lt h i) ν W z (he h i z hz)

end TetrominoDeposition.Cell
