/- Le Chen. A4. From Shells/Count/Exc{Bounds,Halves}. Closed insertion band and square
payments for every decision. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Clip
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed

open Graphical Shells Anchor
open Shells.Variables (Scales)

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)
open Shells.Count.Exc (Portion extra step step_window first_exit last_entry length_pos length_cut near wide edge_distance)
open Addition (gain)

namespace Exc

structure Bounds (X Y : AxisZ) (v W L u b y : ℝ) : Prop where
  cutX : Cutting X
  cutY : Cutting Y
  keep : ∀ t z, Launch X t z → Launch Y t z
  added : ∀ t z, Launch Y t z → ¬ Launch X t z →
    t ∈ Icc u (u+b) ∧ z.1 ∈ siteWindow y W
  width : 2 ≤ W
  pos : 0 < L
  loss : Loss Y v W L u b y
  stay : ∀ q, Shells.Common.Segment u b y (3*W) Y q → gain v q ≤ L
  old : ∀ q, Portion X u b q → q.start ∈ siteWindow y (4*W) →
    q.finish ∈ siteWindow y (4*W) → gain v q ≤ L

def Short (Y : AxisZ) (v W L u b y : ℝ) (n : ℕ) : Prop :=
  ∀ p : History, p.steps.length < n → Portion Y u b p → p.start ∈ siteWindow y (W+1) →
    p.finish ∈ siteWindow y (W+1) → gain v p ≤ L

variable {X Y : AxisZ} {v W L u b y : ℝ} {p q : History}

lemma Bounds.join (D : Bounds X Y v W L u b y)
    (hp : Portion X u b p) (hq : Portion X u b q)
    (ha : p.last = q.first) (he : p.finish = q.start)
    (hi : p.start ∈ siteWindow y (4*W)) (hj : q.finish ∈ siteWindow y (4*W)) :
    gain v p + gain v q ≤ L := by
  have hp' : p.Across X none p.first p.last := ⟨hp.1,rfl,rfl⟩
  have hq' : q.Across X none p.last q.last := ⟨hq.1,ha.symm,rfl⟩
  obtain ⟨hr,hf⟩ := Diameter.splice_two D.cutX hp' hq' he
  rw [← add_join ha]
  exact D.old (p.join q) ⟨hr.1,hp.2.1,hq.2.2⟩ hi (hf.symm ▸ hj)

variable {n : ℕ}

lemma Bounds.left (D : Bounds X Y v W L u b y) (hs : Short Y v W L u b y n)
    (hp : Portion Y u b p) (hn : p.steps.length < n)
    (hi : p.start ∈ siteWindow y (W+1)) (hj : p.finish ∉ siteWindow y (3*W)) :
    ∃ q, Portion X u b q ∧ q.last = p.last ∧ q.finish = p.finish ∧
      q.start ∈ siteWindow y (4*W) ∧ gain v p ≤ gain v q - 3*L := by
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
      q.finish ∈ siteWindow y (4*W) ∧ gain v p ≤ gain v q - 3*L := by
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

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
