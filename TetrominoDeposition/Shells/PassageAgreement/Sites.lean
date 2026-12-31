/-
Le Chen. Sites on the two layers of the first decision. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PassageAgreement.Window

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PassageAgreement

open Graphical

abbrev path (a : Layer) (s : Time) (i : ℤ) (ds : List Decision) : History :=
  ⟨a,pre s,i,ds⟩

variable {a c : Layer} {s : Time} {i : ℤ} {d : Decision} {ds : List Decision}

lemma site_nil : (path a s i []).site c = i := rfl

lemma site_before (h : c < d.post) :
    (path a s i (d :: ds)).site c = i := by
  simp [History.site, History.word, h.not_ge, Cell.tracedSites]

lemma site_post (h : d.post ≤ c) :
    (path a s i (d :: ds)).site c = (path d.post s (i+d.move) ds).site c := by
  simp [History.site, History.word, h, Cell.tracedSites]

lemma finish_post (h : d.post ≤ pre s) :
    (path a s i (d :: ds)).finish = (path d.post s (i+d.move) ds).finish :=
  site_post h

lemma reward_cons :
    (path a s i (d :: ds)).reward =
      d.reward + (path d.post s (i+d.move) ds).reward := by
  simp [History.reward]

lemma word_cons :
    (path a s i (d :: ds)).word = d.move :: (path d.post s (i+d.move) ds).word := rfl

end TetrominoDeposition.Shells.PassageAgreement
