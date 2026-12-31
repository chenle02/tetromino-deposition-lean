/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

lemma legal_move (hc : Legal b C) (i : ℤ × ℕ) : -1 ≤ C i ∧ C i ≤ 1 := by
  have he := hc i
  rw [(cell_data _).2.1] at he
  split at he <;> simp at he <;> omega

lemma parent_last (hn : regular n) (b : Bits) (hw : BddAbove w) (y : ℤ) :
    (∀ u ∈ w, ¬ ring n y u) ∨
      ∃ u ∈ w, ring n y u ∧ ∀ v ∈ w, ring n y v → v ≤ u := by
  obtain ⟨t,ht⟩ := hw
  rcases last_or_none (t:=t) (w:=w) hn (marks b) y (fun _ hv => ht hv)
    with no | ⟨u,i,g,hg⟩
  · exact .inl fun v hv hr => no v hv (cover_iff.mpr hr)
  · exact .inr ⟨u,hg.mem,cover_iff.mp hg.covers,
      fun v hv hr => hg.maximal v hv (cover_iff.mpr hr)⟩

lemma follows_unique (h : follows n C w y l) (h' : follows n C w y m) : l = m := by
  induction l generalizing w y m with
  | nil =>
    cases m with
    | nil => rfl
    | cons c m =>
      obtain ⟨u,hu,hr,_⟩ := h'
      exact (h u hu hr).elim
  | cons c l ih =>
    obtain ⟨u,hu,hr,last,hc,ht⟩ := h
    cases m with
    | nil => exact (h' u hu hr).elim
    | cons e m =>
      obtain ⟨v,hv,hf,hmax,he,hm⟩ := h'
      have eq := (last v hv hf).antisymm (hmax u hu hr)
      subst v
      rw [←hc] at he
      subst e
      exact congrArg (List.cons c) (ih ht hm)

end TetrominoDeposition.Cell
