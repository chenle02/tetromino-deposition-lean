/-
Le Chen. From histories to words, including every reward. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PassageAgreement.Tail

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PassageAgreement

open Graphical

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {a : Layer} {s r : Time}
  {i : ℤ} {d : Decision} {ds : List Decision}

/-- Read a valid finite history as an incoming physical route. -/
lemma to_route (hn : regular n) (h : (path a s i ds).Valid (axis n b u) none) :
    Route n (Cell.marks b) s i (window a s) (path a s i ds).word
      (path a s i ds).finish (path a s i ds).reward := by
  induction ds generalizing a i with
  | nil => exact .stop ((empty_iff hn).mp h).2.2
  | cons d ds ih =>
    obtain ⟨r,hr,hfire,he,hread⟩ := first_action hn h
    have hp : d.post = post r := congrArg Decision.post he
    have hz : d.tag = tagAt n b i r := congrArg Decision.tag he
    have ht := ih (valid_tail hn h hr hp)
    rw [window_post] at ht
    have hrew : d.reward = weight (Cell.cell (colour n b i r)) (i-i) d.move := by
      rw [Decision.reward,hz,sub_self]
    rw [word_cons,finish_post (hp.trans_le (post_le_pre.mpr hr.1)),reward_cons,hrew,hp]
    exact .step (a := i) (g := Cell.cell (colour n b i r)) hr ⟨hfire,rfl⟩
      (by simp [(Cell.cell_data _).1]) (latest hn h hp) hread ht

end TetrominoDeposition.Shells.PassageAgreement
