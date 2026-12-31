/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentExistence

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

lemma selected_value (n : Counts) (C : Parents) (w : Set Time) (y : ℤ) :
    selected n C w y = wordValue y (selected n C w y).1 := rfl

lemma selected_spec (hn : good n) (hc : Legal b C) (hw : BddAbove w) (y : ℤ) :
    follows n C w y (selected n C w y).1 := by
  classical
  have he := follows_exists hn hc hw y
  rw [selected,dite_eq_left he]
  exact he.choose_spec

lemma follows_iff (hn : good n) (hc : Legal b C) (hw : BddAbove w) :
    follows n C w y l ↔ l = (selected n C w y).1 :=
  ⟨fun h => follows_unique h (selected_spec hn hc hw y),
    fun he => he.symm ▸ selected_spec hn hc hw y⟩

lemma follows_route (hc : Legal b C) (h : follows n C w y l)
    (hw : ∀ u ∈ w, s < u ∧ Ioo s u ⊆ w) :
    ∃ x q, Route n (marks b) s y w l x q := by
  induction l generalizing y w with
  | nil => exact ⟨_,_,.stop fun v hv hg => h v hv (cover_iff.mp hg)⟩
  | cons c l ih =>
    obtain ⟨u,hu,hr,last,rfl,ht⟩ := h
    have eq : w ∩ Iio u = Ioo s u := by
      ext t
      exact ⟨fun h => ⟨(hw t h.1).1,h.2⟩,fun h => ⟨(hw u hu).2 h,h.2⟩⟩
    rw [eq] at ht
    obtain ⟨x,q,hq⟩ := ih ht (fun _ hv => ⟨hv.1,fun _ hg => ⟨hg.1,hg.2.trans hv.2⟩⟩)
    let g := cell (b (y,leftLim (n y) u))
    have hf : fires n (marks b) y u g := ⟨hr,rfl⟩
    refine ⟨_,_,.step hu hf ?_ (fun _ hv hg => last _ hv (cover_iff.mp hg)) (hc _) hq⟩
    simp only [g,(cell_data _).1,Finset.mem_singleton,sub_self]

lemma selected_route (hn : good n) (hc : Legal b C) (hw : BddAbove w)
    (he : ∀ u ∈ w, s < u ∧ Ioo s u ⊆ w) (y : ℤ) :
    let p := selected n C w y
    Route n (marks b) s y w p.1 p.2.1 p.2.2 := by
  obtain ⟨x,q,h⟩ := follows_route hc (selected_spec hn hc hw y) he
  have eq := (route_value h).trans (selected_value n C w y).symm
  intro p
  change Route n (marks b) s y w (selected n C w y).1 (selected n C w y).2.1
    (selected n C w y).2.2
  rw [←eq]
  exact h

end TetrominoDeposition.Cell
