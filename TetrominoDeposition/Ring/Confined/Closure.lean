/-
Le Chen. Transfer confined one-cell paths with exact lifts and reward. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.Confined.Search
public import TetrominoDeposition.Ring.Confined.Double

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ring

open Graphical Lift Confined

/-- Injectivity permits matching the marks and clocks by representatives.
Once they match, only the sites in V are needed for the deterministic step. -/
theorem confinedTransfer : ConfinedTransfer := by
  intro L _ hL m n r b hm hn a d _ agree s t _ x y q V hV w line small large
  have he : line ↔ small :=
    (match_traces (M:=L) (r:=r) (b:=b) (s:=s) (t:=t) (x:=x) (y:=y) (q:=q) (V:=V)
      hm hn fun z hz => agree z (hV hz)).symm
  have hw : ∀ c ∈ w, isCell c.2 :=
    fun c hc => word_cells L m r t c (List.mem_of_mem_drop hc)
  exact ⟨he,he.trans (trace_doubled hL w hw x y q V).symm⟩

end TetrominoDeposition.Ring
