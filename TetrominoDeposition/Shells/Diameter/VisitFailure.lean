/-
Le Chen. Floor and separation failures yield a box with enough exterior tests. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.VisitPanels
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Diameter.Frame

open Cell (AxisZ)

variable {F : Frame} {X : AxisZ} {n : ℕ} {l : Layout n} {r : Fin n → ℝ}
  {floor : Option ℝ} {j : ℤ}

lemma visit_avoids (hF : F.Ready) {p q : History} (hq : slab F.a F.T X q)
    (hr : RangeCost F.S F.v F.s F.L q) (hj : |(p.site F.c:ℝ)-j*F.R| ≤ F.R)
    (hw : F.w < |(p.site F.c:ℝ)-q.site F.c|) : Avoids (F.box j) q := by
  intro d hd hm he
  change |(q.site d:ℝ)-j*F.R| ≤ 3*F.R at he
  have hg := visit_radius hF hq hr hd hm
  apply hw.not_ge
  rw [abs_le] at hj he hg ⊢
  constructor <;> linarith only [hj.1,hj.2,he.1,he.2,hg.1,hg.2,hF.small,hF.visit_pos]

lemma visit_witness (hF : F.Ready) (hc : F.controlled (l.price r) X)
    (he : F.failure l r floor X) :
    ∃ p y s, Maximum (slab F.a F.T X) (l.price r) ↑(s:ℝ) ∧
      Scores (slab F.a F.T X) (l.price r) p y ∧ s-y ≤ F.S.B F.s ∧
      ∀ j : ℤ, |(p.site F.c:ℝ)-j*F.R| ≤ F.R →
        ¬ F.leads (l.price r) floor j X ∧ Clears F.a F.T (l.price r) (F.box j) floor X s := by
  cases floor with
  | some z =>
    obtain ⟨s,hm,hz⟩ := he
    change s ∈ Icc z (z+F.S.B F.s) at hz
    obtain ⟨⟨p,hp⟩,hmax⟩ := maximum_iff.mp hm
    refine ⟨p,s,s,hm,hp,by rw [sub_self]; exact hF.sB.le,fun j _ => ⟨?_,?_,?_⟩⟩
    · rintro ⟨q,u,hq,hu⟩
      linarith only [hu.1 z rfl,hmax q u hq,hz.2,hF.visit_gap]
    · rintro _ h
      exact (Option.some.inj h) ▸ hz.1
    · exact fun q u hq _ => hmax q u hq
  | none =>
    obtain ⟨_,s,hm,p,y,hp,hy,q,w,hq,hw,hd⟩ := wide_at_iff.mp he
    have hr := hc q ((contender_at hm).mpr ⟨w,hq,hw⟩)
    have hmax := (maximum_iff.mp hm).2
    refine ⟨p,y,s,hm,hp,hy,fun j hj => ⟨?_,?_,?_⟩⟩
    · rintro ⟨k,u,hk,hu⟩
      have ha := visit_avoids hF hq.1 hr hj hd
      linarith only [hu.2 q w hq ha,hmax k u hk,hw,hF.visit_gap]
    · simp
    · exact fun k u hk _ => hmax k u hk

lemma fail_visits (hF : F.Ready) (hX : Cutting X) (hu : F.usable X)
    (hc : F.controlled (l.price r) X)
    (hstart : ∀ p y, Scores (slab F.a F.T X) (l.price r) p y →
      |(p.start:ℝ)| + F.L*F.S.W F.T ≤ (F.G-1)*F.W)
    (he : F.failure l r floor X) :
    ∃ j ∈ F.boxes, ¬ F.leads (l.price r) floor j X ∧ ∃ I : Finset (ℕ × ℤ),
      I ⊆ F.tests ∧ F.m ≤ 2*I.card ∧ ∀ i ∈ I, F.bridge (l.price r) floor j i X := by
  obtain ⟨p,y,s,hm,hp,hy,hj⟩ := visit_witness hF hc he
  have hr := hc p ((contender_at hm).mpr ⟨y,hp,hy⟩)
  obtain ⟨j,hbox,hnear⟩ := visit_center hF hX hp.1 hr (hstart p y hp)
  obtain ⟨hn,hclear⟩ := hj j hnear
  exact ⟨j,hbox,hn,visit_many hF hX hu hp hr (hstart p y hp) hnear hclear hy⟩

end TetrominoDeposition.Shells.Diameter.Frame
