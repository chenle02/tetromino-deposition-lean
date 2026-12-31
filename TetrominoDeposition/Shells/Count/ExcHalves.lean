/-
Le Chen. The old portions on either side of a visit outside the large window. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcBounds

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {X Y : AxisZ} {v W L u b y : ℝ} {p : History} {n : ℕ}

lemma Bounds.left (D : Bounds X Y v W L u b y) (hs : Short Y v W L u b y n)
    (hp : Portion Y u b p) (hn : p.steps.length < n)
    (hi : p.start ∈ siteWindow y (W+1)) (hj : p.finish ∉ siteWindow y (3*W)) :
    ∃ q, Portion X u b q ∧ q.last = p.last ∧ q.finish = p.finish ∧
      q.start ∈ siteWindow y (4*W) ∧ p.centered v ≤ q.centered v - 3*L := by
  rcases exc_decompose D.cutY D.keep D.added hp.1 with ho|⟨a,c,_,hc,hw,_,_,_,h,_,ho⟩
  · obtain ⟨q,hq,he,hf,hw,hb⟩ := clip_left D.cutX D.cutY D.width D.loss hp ho hi hj
    exact ⟨q,hq,he,hf,hw,by linarith only [hb,D.pos]⟩
  have hh : p.On none c := ⟨hc,hw.1.trans hw.2.1,hw.2.2⟩
  obtain ⟨hl,h₁,h₂⟩ := hp.left D.cutY hh
  obtain ⟨hr,h₃,h₄⟩ := hp.right D.cutY hh
  have hk := length_cut D.cutY hp.1 hh
  have hv := hs _ (show (p.restrict p.first c).steps.length < n by omega) hl
    (h₁.symm ▸ hi) (h₂.symm ▸ h)
  obtain ⟨q,hq,he,hf,hw',hb⟩ := clip_left D.cutX D.cutY D.width D.loss hr ho
    (h₃.symm ▸ h) (h₄.symm ▸ hj)
  refine ⟨q,hq,he,hf.trans h₄,hw',?_⟩
  rw [add_cut D.cutY hp.1 hh v]
  linarith only [hb,hv]

lemma Bounds.right (D : Bounds X Y v W L u b y) (hs : Short Y v W L u b y n)
    (hp : Portion Y u b p) (hn : p.steps.length < n)
    (hi : p.start ∉ siteWindow y (3*W)) (hj : p.finish ∈ siteWindow y (W+1)) :
    ∃ q, Portion X u b q ∧ q.first = p.first ∧ q.start = p.start ∧
      q.finish ∈ siteWindow y (4*W) ∧ p.centered v ≤ q.centered v - 3*L := by
  rcases exc_decompose D.cutY D.keep D.added hp.1 with ho|⟨a,c,ha,_,hw,_,_,h,_,ho,_⟩
  · obtain ⟨q,hq,he,hf,hw,hb⟩ := clip_right D.cutX D.cutY D.width D.loss hp ho hi hj
    exact ⟨q,hq,he,hf,hw,by linarith only [hb,D.pos]⟩
  have hh : p.On none a := ⟨ha,hw.1,hw.2.1.trans hw.2.2⟩
  obtain ⟨hl,h₁,h₂⟩ := hp.left D.cutY hh
  obtain ⟨hr,h₃,h₄⟩ := hp.right D.cutY hh
  have hk := length_cut D.cutY hp.1 hh
  have hv := hs _ (show (p.restrict a p.last).steps.length < n by omega) hr
    (h₃.symm ▸ h) (h₄.symm ▸ hj)
  obtain ⟨q,hq,he,hf,hw',hb⟩ := clip_right D.cutX D.cutY D.width D.loss hl ho
    (h₁.symm ▸ hi) (h₂.symm ▸ h)
  refine ⟨q,hq,he,hf.trans h₁,hw',?_⟩
  rw [add_cut D.cutY hp.1 hh v]
  linarith only [hb,hv]

end Exc

end TetrominoDeposition.Shells.Count
