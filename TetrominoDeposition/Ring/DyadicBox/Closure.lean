/-
Le Chen. The deterministic conclusion of the finite dyadic tests. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.DyadicBox.Extend
public import TetrominoDeposition.Ring.DyadicBox.Charge

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

open Graphical Box

/-- Charge the enclosing grid interval and undo only its extra centring.
The path extension leaves both lifted endpoint sites unchanged. -/
theorem dyadicBox : DyadicBox := by
  intro n m hn
  refine ⟨segment_ordinary n m,?_⟩
  intro s t _ J k v d E hv hd he hc a b hs hab ht w hi ho hw x y q V hV h
  obtain ⟨p,u,hp,hu,_,hpa,hlt,hbu,hlen⟩ := round_grid k hs hab ht
  obtain ⟨r,hr,full⟩ := extend_segment hn hpa hab hbu hi ho (fun ha => hlt (hw ha).1) h
  have test : paid n m J v d (grid s t k p) (grid s t k u)
      (2 * ∑ j ∈ Finset.range (k+1), E j) := aligned hd he hc hp hu
  exact bound.shorten hv hr _ hlen (test x y r V hV full)

end TetrominoDeposition.Ring
