/-
Le Chen. From a last cover and a valid tail to a valid history. Book, Chapter 16.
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

/-- Prepend the latest cover. A putative missing decision before this
post-layer is forced to be the very same launch, including its colour. -/
lemma valid_cons (hn : regular n) (ha : IsLayer none a) (hr : r ∈ window a s)
    (hfire : ring n i r) (last : ∀ t ∈ window a s, cover n (Cell.marks b) i t → t ≤ r)
    {c : ℤ} (hread : c ∈ readers (Cell.cell (colour n b i r)))
    (h : (path (post r) s (i+c) ds).Valid (axis n b u) none) :
    (path a s i (action n b i r c :: ds)).Valid (axis n b u) none := by
  obtain ⟨_,_,ho,hsound,hall⟩ := (valid_iff hn).mp h
  let d := action n b i r c
  have hd : a ≤ post r := hr.2.trans (pre_lt_post r).le
  have eq {t : Time} (ht : post r ≤ pre t) :
      (path a s i (d :: ds)).site (pre t) = (path (post r) s (i+c) ds).site (pre t) :=
    site_post (d := d) ht
  change (path a s i (d :: ds)).Valid _ _
  refine (valid_iff hn).mpr ⟨ha,hd.trans (post_le_pre.mpr hr.1),
    List.pairwise_cons.mpr ⟨?_,ho⟩,?_,?_⟩
  · intro e he
    obtain ⟨_,t,ht,_,heq,_⟩ := hsound e he
    exact (ht.2.trans_lt (pre_lt_post t)).trans_eq heq.symm
  · intro e he
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨hread,r,hr,?_⟩
      rw [site_before (pre_lt_post r)]
      exact ⟨hfire,rfl,rfl⟩
    · obtain ⟨had,t,ht,hf,hp,hz⟩ := hsound e he
      refine ⟨had,t,⟨ht.1,hd.trans ht.2⟩,?_⟩
      rw [eq ht.2]
      exact ⟨hf,hp,hz⟩
  · intro t ht hf
    rcases le_or_gt (post r) (pre t) with hl | hl
    · rw [eq hl] at hf ⊢
      obtain ⟨e,he,hp,hz⟩ := hall t ⟨ht.1,hl⟩ hf
      exact ⟨e,List.mem_cons_of_mem _ he,hp,hz⟩
    · rw [site_before (d := d) hl] at hf ⊢
      have htr := last t ht (Cell.cover_iff.mpr hf)
      have et : t = r := le_antisymm htr (le_of_not_gt fun e => hl.not_ge (post_le_pre.mpr e))
      subst t
      exact ⟨d,List.mem_cons_self,rfl,rfl⟩

end TetrominoDeposition.Shells.PassageAgreement
