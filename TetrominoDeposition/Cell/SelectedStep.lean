/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentPieces

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

variable {stay : Bool} {R : Bits} {h : Profile ℝ} {T : Time} {g : Mark}

lemma chosen_at_last (hn : good n) (hc : Legal b C) (hw : BddAbove w)
    (hu : u ∈ w) (hr : ring n y u) (hm : ∀ v ∈ w, ring n y v → v ≤ u) :
    let c := C (y,leftLim (n y) u)
    (selected n C w y).1 = c :: (selected n C (w ∩ Iio u) (y+c)).1 := by
  intro c
  apply ((follows_iff hn hc hw).mp ?_).symm
  exact ⟨u,hu,hr,hm,rfl,selected_spec hn hc (hw.mono inter_subset_left) (y+c)⟩

lemma selected_step (hn : good n) (hc : Legal b C) (hw : BddAbove w)
    (hsub : ∀ i ∈ w, r < i ∧ Ioo r i ⊆ w)
    (hu : u ∈ w) (hr : ring n y u) (hm : ∀ v ∈ w, ring n y v → v ≤ u) :
    let p := (y,leftLim (n y) u)
    let z := y + C p
    selected n C w y = extend (cell (b p)) 0 (C p) (selected n C (Ioo r u) z) := by
  intro p z
  have he : w ∩ Iio u = Ioo r u := by
    ext i
    exact ⟨fun h => ⟨(hsub i h.1).1,h.2⟩,fun h => ⟨(hsub u hu).2 h,h.2⟩⟩
  have hl := chosen_at_last hn hc hw hu hr hm
  dsimp only at hl
  rw [he] at hl
  have hf : fires n (marks b) y u (cell (b p)) := ⟨hr,rfl⟩
  have ht := selected_route (s:=r) hn hc (w:=Ioo r u) ⟨u,fun _ h => h.2.le⟩
    (fun _ hi => ⟨hi.1,fun _ hj => ⟨hj.1,hj.2.trans hi.2⟩⟩) z
  have hq := route_value (Route.step hu hf (by simp [(cell_data _).1])
    (fun _ hv hg => hm _ hv (cover_iff.mp hg)) (hc p) ht)
  rw [sub_self] at hq
  rw [selected_value n C w y,hl]
  exact hq.symm

end TetrominoDeposition.Cell
