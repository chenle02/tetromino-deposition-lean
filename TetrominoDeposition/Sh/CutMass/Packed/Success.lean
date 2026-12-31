/- Le Chen. A4. A common departure forces a meeting on its pre-face, including when both decisions stay. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Attach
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

open Addition (gain Segment)
open Shells.Count.Exc (Portion)
open Shells.CuttingPlanarity (cutting site_initial)

variable {n m : Counts} {d : Data} {v K r b h L : ℝ} {S : Scales} {z : Point}
  {A : Sources} {p q : History}

lemma on_use {s : ℝ} {w : Cell.Tag} (hp : p.Valid (axis m) none) (hu : p.Uses s w) :
    p.On none (before s) ∧ p.site (before s) = w.1 := by
  obtain ⟨a,ha,rfl,hz⟩ := hu
  refine ⟨(Selected.action_before hp a ha).1,?_⟩
  obtain ⟨_,_,_,_,hr⟩ := hp.2.2.2.2.1 a ha
  obtain ⟨t,e,_,rfl,hpost,htag⟩ := Diameter.splice_required.mp hr
  rw [hpost]
  exact congrArg Prod.fst (Option.some.inj (htag.symm.trans hz))

lemma early {x y : History} (hp : path n (pre d.T) (post 0) p)
    (hq : path n (pre d.T) (post 0) q)
    (hx : path m (pre d.T) (post 0) x) (hx' : Trace (pre d.T) (lo d z r) p x)
    (hy' : Trace (pre d.T) (lo d z r) q y)
    (hs : Separate d (z.1-2*r) p q) : Separate d (z.1-2*r) x y := by
  intro a ha hm
  have hb : pre d.T ≤ a := hx.2.1.symm.trans_le hm.1.2.1
  have ht := show a ∈ Icc (pre d.T) (post 0) from ⟨hb,ha.trans (layer_on _ _ _).2.2⟩
  refine hs a ha ⟨on_path hp hm.1.1 ht,on_path hq hm.1.1 ht,?_⟩
  rw [← hx' a hm.1.1 ⟨hb,ha⟩,← hy' a hm.1.1 ⟨hb,ha⟩,hm.2.2]

namespace Change

variable (C : Change S d n m v K r b h L z)
include C

lemma interior {c : Layer} (hp : CorePiece d z b (S.W r) m p) (hc : p.On none c) :
    (∃ t ∈ Icc z.1 (z.1+r), ∃ e, c = atLayer d t e) ∧ c ≤ atLayer d (z.1+r) false := by
  have hl : time p.first ≤ time c := Prod.Lex.monotone_fst _ _ hc.2.1
  have hu : time c ≤ time p.last := Prod.Lex.monotone_fst _ _ hc.2.2
  exact C.face hc.1 ⟨hp.1.2.2.1.trans (add_le_add_left hl _),
    (add_le_add_left hu _).trans hp.1.2.2.2.1⟩

lemma success (hc : Candidate S d n v K r z) :
    After d m r (S.W r) K (8*(K*S.B r)) z ∧
    (∀ A ∈ ({d.A,d.right} : Set Sources), value m d v A ≤ value n d v A + 4*(K*S.B r) + L) := by
  obtain ⟨_,p,q,hp,hq,hs⟩ := hc
  obtain ⟨w,hw,hh,ha,hb⟩ := C.best hp hq
  have hv := C.control.2.1 _ hw.1
  obtain ⟨hl,x,hx,hx',hxw⟩ := C.attach hp hw hh ha
  obtain ⟨hr,y,hy,hy',_⟩ := C.attach hq hw hh hb
  refine ⟨⟨⟨x,y,hx,hy,early hp.1.1 hq.1.1 hx.1 hx' hy' ((apart_iff hp.1.1 hq.1.1).mp hs),
    hxw⟩,?_,?_⟩,?_⟩
  · intro a c h₁ h₂ he
    obtain ⟨s,hs,hs',hs₀⟩ := C.high hp hl h₁
    obtain ⟨t,ht,ht',ht₀⟩ := C.high hq hr h₂
    refine C.control.2.2.1 s t hs.1 ht.1 hs₀ ht₀
      ((keys_disjoint C.new.1 hs.1.2.1 hs.1.1 ht.1.2.1 ht.1.1).mpr ?_)
    intro i k hu hu'
    obtain ⟨h₃,h₄⟩ := on_use hs.1.1.1 hu
    obtain ⟨h₅,h₆⟩ := on_use ht.1.1.1 hu'
    exact he _ (C.interior hs h₃).2 ⟨(hs' _ h₃).1,(ht' _ h₅).1,
      ((hs' _ h₃).2.trans h₄).trans ((ht' _ h₅).2.trans h₆).symm⟩
  · intro a h₁
    obtain ⟨s,hs,hs',_⟩ := C.high hp hl h₁
    have hu : s.On none s.first := ⟨hs.1.2.1.1,le_rfl,hs.1.2.1.2.2.1⟩
    obtain ⟨t,ht,e,he⟩ := (C.interior hs hu).1
    refine ⟨t,ht,e,?_⟩
    rw [← he,(hs' _ hu).2,site_initial hs.1.1.1]
    exact le_trans hs.2.1 (show S.W r + 1 ≤ 4*S.W r by linarith only [C.hw])
  · rintro A (rfl|he)
    · exact ha.trans (by gcongr)
    · rw [Set.mem_singleton_iff.mp he]
      exact hb.trans (by gcongr)

end Change

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
