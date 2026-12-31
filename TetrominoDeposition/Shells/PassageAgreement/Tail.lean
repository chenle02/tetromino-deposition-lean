/-
Le Chen. Remove the first decision and exclude its physical time. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PassageAgreement.First

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PassageAgreement

open Graphical

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {a : Layer} {s r : Time}
  {i : ℤ} {d : Decision} {ds : List Decision}

lemma valid_tail (hn : regular n)
    (h : (path a s i (d :: ds)).Valid (axis n b u) none)
    (hr : r ∈ window a s) (hp : d.post = post r) :
    (path (post r) s (i+d.move) ds).Valid (axis n b u) none := by
  obtain ⟨_,_,ho,hsound,hall⟩ := (valid_iff hn).mp h
  obtain ⟨head,tail⟩ := List.pairwise_cons.mp ho
  refine (valid_iff hn).mpr ⟨post_layer r,post_le_pre.mpr hr.1,tail,?_,?_⟩
  · intro e he
    obtain ⟨had,t,ht,hfire,hq,hz⟩ := hsound e (List.mem_cons_of_mem _ he)
    have hlt : post r < post t := hp.symm.trans_lt ((head e he).trans_eq hq)
    have hle := post_le_pre.mpr (post_lt_post.mp hlt)
    rw [site_post (hp.trans_le hle),hp] at hfire hz
    exact ⟨had,t,⟨ht.1,hle⟩,hfire,hq,hz⟩
  · intro t ht hfire
    have hs : (path a s i (d :: ds)).site (pre t) =
        (path (post r) s (i+d.move) ds).site (pre t) := by
      rw [site_post (hp.trans_le ht.2),hp]
    have hw : t ∈ window a s := ⟨ht.1,hr.2.trans ((pre_lt_post r).le.trans ht.2)⟩
    obtain ⟨e,he,hq,hz⟩ := hall t hw (by rwa [hs])
    rw [hs] at hz
    rcases List.mem_cons.mp he with he | he
    · have lt : post r < post t := ht.2.trans_lt (pre_lt_post t)
      exact (lt.ne (hp.symm.trans ((congrArg Decision.post he.symm).trans hq))).elim
    · exact ⟨e,he,hq,hz⟩

end TetrominoDeposition.Shells.PassageAgreement
