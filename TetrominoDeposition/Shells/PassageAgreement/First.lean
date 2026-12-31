/-
Le Chen. The first decision is forced by the last occupied launch. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.PassageAgreement.Validity

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PassageAgreement

open Graphical

variable {n : Counts} {b : Cell.Bits} {u : Cell.RecordZ} {a : Layer} {s r : Time}
  {i : ℤ} {d : Decision} {ds : List Decision}

def action (n : Counts) (b : Cell.Bits) (i : ℤ) (r : Time) (c : ℤ) : Decision :=
  ⟨post r,tagAt n b i r,c⟩

lemma empty_iff (hn : regular n) :
    (path a s i []).Valid (axis n b u) none ↔
      IsLayer none a ∧ a ≤ pre s ∧ (∀ r ∈ window a s, ¬cover n (Cell.marks b) i r) := by
  simp [valid_iff hn,site_nil,Cell.cover_iff]

/-- The first decision's pre-layer is still at the starting site. -/
lemma first_action (hn : regular n)
    (h : (path a s i (d :: ds)).Valid (axis n b u) none) :
    ∃ r ∈ window a s, ring n i r ∧ d = action n b i r d.move ∧
      d.move ∈ readers (Cell.cell (colour n b i r)) := by
  obtain ⟨had,r,hr,hfire,hp,ht⟩ :=
    (valid_iff hn |>.mp h).2.2.2.1 d List.mem_cons_self
  have hs : (path a s i (d :: ds)).site (pre r) = i :=
    site_before ((pre_lt_post r).trans_eq hp.symm)
  rw [hs] at hfire ht
  refine ⟨r,hr,hfire,?_,?_⟩
  · exact congrArg₂ (fun x y => Decision.mk x y d.move) hp ht
  · unfold Decision.Allowed at had
    rw [ht] at had
    exact had

lemma latest (hn : regular n)
    (h : (path a s i (d :: ds)).Valid (axis n b u) none) (hp : d.post = post r) :
    ∀ t ∈ window a s, cover n (Cell.marks b) i t → t ≤ r := by
  intro t ht hc
  by_contra! hlt
  have he : post t < d.post := (post_lt_post.mpr hlt).trans_eq hp.symm
  obtain ⟨_,_,ho,_,hall⟩ := (valid_iff hn).mp h
  have hs : (path a s i (d :: ds)).site (pre t) = i :=
    site_before ((pre_lt_post t).trans he)
  obtain ⟨e,hm,eq,_⟩ := hall t ht (by rw [hs]; exact Cell.cover_iff.mp hc)
  rw [← eq] at he
  rcases List.mem_cons.mp hm with rfl | hm
  · exact lt_irrefl _ he
  · exact he.not_ge ((List.pairwise_cons.mp ho).1 e hm).le

end TetrominoDeposition.Shells.PassageAgreement
