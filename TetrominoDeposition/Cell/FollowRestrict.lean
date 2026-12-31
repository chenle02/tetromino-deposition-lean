/-
Le Chen. Parent choices on the line, path order and coalescence. Book, Chapters 13 and 16.
-/
module

public import TetrominoDeposition.Cell.ParentStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Bits} {C D : Parents} {s r t u v : Time}
  {w a d : Set Time} {x y z c e : ℤ} {l m : List ℤ} {k : ℕ}

lemma before_step (h : follows n C w y l) (hq : ∀ v ∈ w, ring n y v → v < u) :
    follows n C (w ∩ Iio u) y l := by
  cases l with
  | nil => exact fun _ hv => h _ hv.1
  | cons c l =>
    obtain ⟨v,hv,hr,last,hc,ht⟩ := h
    have he := hq v hv hr
    have eq : w ∩ Iio u ∩ Iio v = w ∩ Iio v := by
      ext i
      exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h => ⟨⟨h.1,lt_trans h.2 he⟩,h.2⟩⟩
    exact ⟨v,⟨hv,he⟩,hr,fun i hi => last i hi.1,hc,by rw [eq]; exact ht⟩

lemma ring_distinct (hn : regular n) (hx : ring n x u) (hy : ring n y u) : x = y := by
  by_contra h
  exact hy.2.ne (((hn x).2.2.2.2 u hx).2 y (Ne.symm h)).symm

lemma right_shift (hc : Legal b C) (hr : ring n x u) (hxy : x ≤ y)
    (hu : u ∈ w) (hq : ∀ v ∈ w, ring n y v → v < u) :
    x + C (x,leftLim (n x) u) ≤ y := by
  have hx := (legal_move hc (x,leftLim (n x) u)).2
  have hne : x ≠ y := by rintro rfl; exact (lt_irrefl u) (hq u hu hr)
  omega

lemma left_shift (hd : Legal b D) (hr : ring n y u) (hxy : x ≤ y)
    (hu : u ∈ w) (hq : ∀ v ∈ w, ring n x v → v < u) :
    x ≤ y + D (y,leftLim (n y) u) := by
  have hy := (legal_move hd (y,leftLim (n y) u)).1
  have hne : x ≠ y := by rintro rfl; exact (lt_irrefl u) (hq u hu hr)
  omega

end TetrominoDeposition.Cell
