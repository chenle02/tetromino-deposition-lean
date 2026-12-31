/-
Le Chen. Joining across two cuts and replacing the middle segment. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.SpliceCut

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter

open Cell (AxisZ)

variable {X : AxisZ} {p q r : History} {u a b v : Layer}

lemma splice_two (h : Cutting X) (hp : p.Across X none u a) (hq : q.Across X none a b)
    (he : p.finish = q.start) :
    (p.join q).Across X none u b ∧ (p.join q).finish = q.finish := by
  have ha := hp.2.2.trans hq.2.1.symm
  obtain ⟨hw,_,_,hr⟩ := h.2.2 p q none hp.1 hq.1 ha he
  have hs : (p.join q).Within q.first q.last :=
    ⟨hp.1.2.2.1.trans_eq ha,hq.1.2.2.1,le_rfl⟩
  have hf := (splice_restrict h hw.1 hq.1.1 hq.1.2.1 hs).2.2
  rw [hr] at hf
  exact ⟨⟨hw.1,hp.2.1,hq.2.2⟩,hf.symm⟩

lemma splice_join (h : Cutting X)
    (hp : p.Across X none u a) (hq : q.Across X none a b) (hr : r.Across X none b v)
    (hpq : p.finish = q.start) (hqr : q.finish = r.start) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = r.finish ∧
      w.reward = p.reward + q.reward + r.reward := by
  obtain ⟨he,hf⟩ := splice_two h hp hq hpq
  obtain ⟨hw,hg⟩ := splice_two h he hr (hf.trans hqr)
  exact ⟨_,hw,rfl,hg,by rw [splice_join_reward,splice_join_reward]⟩

lemma splice_outer (h : Cutting X) (hp : p.Across X none u v)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    (p.restrict p.first a).Across X none u a ∧
    (p.restrict p.first a).start = p.start ∧ (p.restrict p.first a).finish = p.site a ∧
    (p.restrict b p.last).Across X none b v ∧
    (p.restrict b p.last).start = p.site b ∧ (p.restrict b p.last).finish = p.finish := by
  obtain ⟨hl,hab,hr⟩ := hw
  obtain ⟨hu,_,hf⟩ := splice_restrict h hp.1 hp.1.1 ha ⟨le_rfl,hl,hab.trans hr⟩
  obtain ⟨hv,_,hg⟩ := splice_restrict h hp.1 hb hp.1.2.1 ⟨hl.trans hab,hr,le_rfl⟩
  exact ⟨⟨hu.1,hp.2.1,rfl⟩,(splice_start h hp.1).symm,hf,
    ⟨hv.1,rfl,hp.2.2⟩,rfl,hg⟩

lemma splice_replace (h : Cutting X) (hp : p.Across X none u v)
    (hw : p.Within a b) (hq : q.Across X none a b)
    (hi : q.start = p.site a) (hj : q.finish = p.site b) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = p.finish ∧
      w.reward = p.reward - (p.restrict a b).reward + q.reward := by
  have ha : IsLayer none a := hq.2.1 ▸ hq.1.1
  have hb : IsLayer none b := hq.2.2 ▸ hq.1.2.1
  obtain ⟨hl,h₁,h₂,hr,h₃,h₄⟩ := splice_outer h hp ha hb hw
  obtain ⟨w,h₅,h₆,h₇,h₈⟩ := splice_join h hl hq hr (h₂.trans hi.symm) (hj.trans h₃.symm)
  refine ⟨w,h₅,h₆.trans h₁,h₇.trans h₄,?_⟩
  rw [h₈,splice_reward h hp.1 ha hb hw]
  omega

end TetrominoDeposition.Shells.Diameter
