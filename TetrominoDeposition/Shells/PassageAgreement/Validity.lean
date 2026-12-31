/-
Le Chen. Valid histories in physical time, including recorded stays. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PassageAgreement.Clock
public import TetrominoDeposition.Shells.PassageAgreement.Sites

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PassageAgreement

open Graphical

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {a : Layer} {s r : Time}
  {i : ℤ} {d : Decision} {ds : List Decision}

abbrev tagAt (n : Counts) (b : Cell.Bits) (i : ℤ) (r : Time) :=
  some (i, colour n b i r)

/-- Express both conditions of validity using physical times. -/
lemma valid_iff (hn : regular n) :
    (path a s i ds).Valid (axis n b u) none ↔
      IsLayer none a ∧ a ≤ pre s ∧ ds.Pairwise (fun d e => d.post < e.post) ∧
      (∀ d ∈ ds, d.Allowed ∧ ∃ r ∈ window a s,
        ring n ((path a s i ds).site (pre r)) r ∧ d.post = post r ∧
        d.tag = tagAt n b ((path a s i ds).site (pre r)) r) ∧
      ∀ r ∈ window a s, ring n ((path a s i ds).site (pre r)) r →
        ∃ d ∈ ds, d.post = post r ∧ d.tag = tagAt n b ((path a s i ds).site (pre r)) r := by
  constructor
  · rintro ⟨ha,_,hs,ho,hsound,hall⟩
    refine ⟨ha,hs,ho,?_,?_⟩
    · intro d hd
      obtain ⟨had,hend,x,hx,hreq⟩ := hsound d hd
      obtain ⟨r,hr,hfire,rfl,hp,ht⟩ := required_time hn hend hreq
      exact ⟨had,r,⟨hr,hx⟩,hfire,hp,ht⟩
    · intro r hr hfire
      exact hall _ _ _ hr.2 (post_le_pre.mpr hr.1) (required_at hn hfire)
  · rintro ⟨ha,hs,ho,hsound,hall⟩
    refine ⟨ha,pre_layer s,hs,ho,?_,?_⟩
    · intro d hd
      obtain ⟨had,r,hr,hfire,hp,ht⟩ := hsound d hd
      refine ⟨had,hp.trans_le (post_le_pre.mpr hr.1),pre r,hr.2,?_⟩
      rw [hp,ht]
      exact required_at hn hfire
    · intro x y z hx hy hreq
      obtain ⟨r,hr,hfire,rfl,rfl,rfl⟩ := required_time hn hy hreq
      exact hall r ⟨hr,hx⟩ hfire

end TetrominoDeposition.Shells.PassageAgreement
