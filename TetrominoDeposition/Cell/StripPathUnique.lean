/-
Le Chen. Visits of the chosen maximizing word on a regular grid. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripPathTarget
public import TetrominoDeposition.Cell.AvoidRoute
public import TetrominoDeposition.Cell.CutRoute

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripPath

variable {n : Counts} {b : Bits} {s t r T : Time} {w : Set Time}
  {x y z a d q : ℤ} {l cs : List ℤ}

/-- Two routes on the same window reading prefixes of one word stop together. -/
lemma agree (h : Route n (marks b) s y w l x q)
    (h' : Route n (marks b) s y w cs z d)
    {e f : List ℤ} (he : l ++ e = cs ++ f) : x = z ∧ q = d := by
  induction h generalizing cs z d with
  | stop no =>
    cases h' with
    | stop => exact ⟨rfl,rfl⟩
    | step ht hf hh => exact (no _ ht ⟨_,_,hf,hh⟩).elim
  | @step y w u i g c l x q hu hf hh hl hc _ ih =>
    cases h' with
    | stop no => exact (no _ hu ⟨_,_,hf,hh⟩).elim
    | @step _ _ v i' g' c' l' z d' hv hf' hh' hl' hc' ht' =>
      have ht := le_antisymm (hl' _ hu ⟨_,_,hf,hh⟩) (hl _ hv ⟨_,_,hf',hh'⟩)
      subst v
      have hi : y = i := sub_eq_zero.mp (Finset.mem_singleton.mp
        (fits_launch (cell_fit b) hf hh hc).1)
      have hi' : y = i' := sub_eq_zero.mp (Finset.mem_singleton.mp
        (fits_launch (cell_fit b) hf' hh' hc').1)
      subst i i'
      have hg : g = g' := hf.2.symm.trans hf'.2
      subst g'
      simp only [List.cons_append, List.cons.injEq] at he
      obtain ⟨rfl,he⟩ := he
      obtain ⟨rfl,rfl⟩ := ih ht' he
      exact ⟨rfl,rfl⟩

end StripPath

end TetrominoDeposition.Cell
