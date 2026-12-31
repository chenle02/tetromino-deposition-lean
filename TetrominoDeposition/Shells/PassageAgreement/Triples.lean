/-
Le Chen. Triple equality and its projection at a specified physical input. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.PassageAgreement.Forward
public import TetrominoDeposition.Shells.PassageAgreement.Backward

@[expose] public section
noncomputable section

open Set Function

namespace TetrominoDeposition.Shells.PassageAgreement

open Graphical

variable {n : Counts} {s t : Time}

lemma triples (hn : regular n) (b : Cell.Bits) (u : Cell.RecordZ) (hst : s ≤ t) (i : ℤ) :
    {w | ∃ p : History, p.Across (axis n b u) none (pre t) (pre s) ∧ p.start = i ∧
      w = (p.word, p.finish, p.reward)} = routes n (Cell.marks b) s t i := by
  ext ⟨cs,y,q⟩
  constructor
  · rintro ⟨⟨a,c,x,ds⟩,⟨hv,ha,hc⟩,hx,he⟩
    change a = pre t at ha
    change c = pre s at hc
    change x = i at hx
    subst a c x
    rw [he]
    have hr := to_route (a := pre t) (s := s) (i := i) (ds := ds) hn hv
    rw [window_pre] at hr
    exact hr
  · intro h
    change Route n (Cell.marks b) s i (Ioc s t) cs y q at h
    rw [← window_pre] at h
    obtain ⟨ds,hv,hw,hf,hq⟩ := of_route hn u (pre_layer t) (pre_le_pre.mpr hst) h
    exact ⟨path (pre t) s i ds,⟨hv,rfl,rfl⟩,rfl,by rw [hw,hf,hq]⟩

lemma endpoint_values (hn : regular n) (b : Cell.Bits) (u : Cell.RecordZ)
    (hst : s ≤ t) (i y : ℤ) :
    History.reward '' {p | Endpoints (axis n b u) none (pre t) (pre s) i y p} =
      Cell.weightsAt n (Cell.marks b) s t y i := by
  ext q
  constructor
  · rintro ⟨p,⟨hp,hi,hy⟩,rfl⟩
    refine ⟨p.word,?_⟩
    change (p.word,y,p.reward) ∈ routes n (Cell.marks b) s t i
    rw [← triples hn b u hst]
    exact ⟨p,hp,hi,by rw [hy]⟩
  · rintro ⟨cs,h⟩
    change (cs,y,q) ∈ routes n (Cell.marks b) s t i at h
    rw [← triples hn b u hst] at h
    obtain ⟨p,hp,hi,he⟩ := h
    obtain ⟨_,hy,hq⟩ := (show cs = p.word ∧ y = p.finish ∧ q = p.reward by simpa using he)
    exact ⟨p,⟨hp,hi,hy.symm⟩,hq.symm⟩

end TetrominoDeposition.Shells.PassageAgreement
