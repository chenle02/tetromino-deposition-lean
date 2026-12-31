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

lemma follow_bounded (hn : regular n) (hc : Legal b C) (k : ℕ)
    {I : Set Time} (hw : BddAbove w) (hw' : ∀ u ∈ w, 0 < u → u ∈ I)
    (hd : ¬chain n 0 k y I) :
    ∃ l, follows n C w y l := by
  induction k generalizing w y I with
  | zero => exact (hd trivial).elim
  | succ k ih =>
    rcases parent_last (w:=w) hn b hw y with no | ⟨u,hu,hr,last⟩
    · exact ⟨[],no⟩
    let c := C (y,leftLim (n y) u)
    have hl : ¬chain n 0 k (y+c) (Ioo 0 u) := by
      intro hh
      apply hd
      refine ⟨u,hw' _ hu hr.1,0,by decide,by simpa using hr,c,readers_range (hc _),?_⟩
      simpa using hh
    obtain ⟨l,h⟩ := ih (I:=Ioo 0 u) (w:=w ∩ Iio u) (hw.mono inter_subset_left)
      (fun _ hv hp => ⟨hp,hv.2⟩) hl
    exact ⟨c::l,u,hu,hr,last,rfl,h⟩

lemma follows_exists (hn : good n) (hc : Legal b C) (hw : BddAbove w) (y : ℤ) :
    ∃ l, follows n C w y l := by
  obtain ⟨t,ht⟩ := hw
  obtain ⟨k,hk⟩ := hn.2 0 t bot_le y
  exact follow_bounded (I:=Ioc 0 t) hn.1 hc (k+1) ⟨t,ht⟩ (fun _ hv hp => ⟨hp,ht hv⟩) hk

end TetrominoDeposition.Cell
