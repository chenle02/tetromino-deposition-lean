/-
Le Chen. One maximizing path and avoidance of moving strips. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.AvoidStripsTarget
public import TetrominoDeposition.Cell.SelectedParent

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {F : ℤ → Set Time} {n : Counts} {b : Bits} {T s t r : Time}
  {y c : ℤ} {top : Bool} {l : List ℤ} {u : ℝ} {X Y : Counts × Bits}

lemma avoiding_route (h : avoids F n b top t y l) :
    ∃ x k, Route n (marks b) 0 y (queryTimes top 0 t) l x k := by
  induction l generalizing t top y with
  | nil =>
    rw [avoids] at h
    exact ⟨_,_,.stop fun _ hr hg => h.2 _ hr (cover_iff.mp hg)⟩
  | cons c l ih =>
    rw [avoids] at h
    obtain ⟨r,hr,hx,hlast,hc,_,hrest⟩ := h
    obtain ⟨x,k,hk⟩ := ih hrest
    let g := cell (b (y,leftLim (n y) r))
    have hf : fires n (marks b) y r g := ⟨hx,rfl⟩
    refine ⟨_,_,.step hr hf ?_ (fun _ hs hg => hlast _ hs (cover_iff.mp hg)) hc hk⟩
    simp only [g,(cell_data _).1,Finset.mem_singleton,sub_self]

lemma avoiding_value (h : avoids F n b true T 0 l) :
    wordValue 0 l ∈ routes n (marks b) 0 T 0 := by
  obtain ⟨x,k,hk⟩ := avoiding_route h
  rw [← route_value hk]
  exact hk

lemma unrestricted_avoid {w : Set Time} {x k : ℤ}
    (h : Route n (marks b) 0 y w l x k) (hw : w = queryTimes top 0 t) :
    avoids (fun _ => ∅) n b top t y l := by
  induction h generalizing top t with
  | stop hn =>
    rw [hw] at hn
    rw [avoids]
    exact ⟨fun _ _ => id,fun _ hr hg => hn _ hr (cover_iff.mpr hg)⟩
  | @step y w r a g c l x k hr hf hit hm hc ht ih =>
    subst w
    have ha := (fits_launch (cell_fit b) hf hit hc).1
    have hay : y = a := sub_eq_zero.mp (Finset.mem_singleton.mp ha)
    subst a
    rw [avoids]
    refine ⟨r,hr,hf.1,fun _ hs hg => hm _ hs (cover_iff.mpr hg),?_,
      fun _ _ => id,ih (top:=false) (t:=r) rfl⟩
    rw [← hf.2] at hc
    exact hc

end Chord

end TetrominoDeposition.Cell
