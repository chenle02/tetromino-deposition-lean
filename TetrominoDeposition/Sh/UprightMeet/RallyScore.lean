/-
Le Chen. I10i, P:sh-bar-count V.4. Comparing bar winners after a switch. Book, Chapters
16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.PanelPay
public import TetrominoDeposition.Shells.Selected.RallyBand
public import TetrominoDeposition.Shells.Selected.RallyRoute
public import TetrominoDeposition.Shells.CuttingPlanarity.Improve
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Shells.Diameter (slab Layout)

open CuttingPlanarity (cutting meet_join meet_symm)
open Selected.Rally (whole)

variable {X : AxisZ} {T b : ℝ} {m n : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ}
  {p q : History} {c : Layer}

lemma price_iff {u : ℝ} : scored (Free site r) p u ↔
    ∃ i, site i = p.start ∧ u = r i + pay p := by
  constructor
  · rintro ⟨v,hv,rfl⟩
    obtain ⟨i,hi,rfl⟩ :=
      (Layout.price_iff (l := .free site) (r := r) (x := p.start) (y := p.finish)).mp hv
    exact ⟨i,hi,rfl⟩
  · rintro ⟨i,hi,rfl⟩
    exact ⟨r i,
      (Layout.price_iff (l := .free site) (r := r) (x := p.start) (y := p.finish)).mpr ⟨i,hi,rfl⟩,rfl⟩

lemma near_start (hp : Near X 0 T (Free site r) b p) : ∃ i, site i = p.start := by
  obtain ⟨_,_,_,hs,_⟩ := hp
  obtain ⟨i,hi,_⟩ := price_iff.mp hs
  exact ⟨i,hi⟩

lemma near_own (hp : Near X 0 T (Free site r) b p) (hq : slab 0 T X q)
    (he : q.start = p.start) : pay q - pay p ≤ b := by
  obtain ⟨_,_,_,hs,hm,hu⟩ := hp
  obtain ⟨i,hi,rfl⟩ := price_iff.mp hs
  have hbound := hm.2 ⟨q,hq,price_iff.mpr ⟨i,hi.trans he.symm,rfl⟩⟩
  linarith only [hbound,hu]

lemma chosen_max (hp : Chosen T site r true X p) (hq : slab 0 T X q)
    (he : q.start = p.start) : pay q ≤ pay p :=
  sub_nonpos.mp (near_own hp.1 hq he)

lemma chosen_near (hp : Chosen T site r true X p) (hb : 0 ≤ b) :
    Near X 0 T (Free site r) b p := by
  obtain ⟨hslab,s,M,hs,hm,hu⟩ := hp.1
  exact ⟨hslab,s,M,hs,hm,hu.trans hb⟩

/-- Switch the two suffixes. The reverse switch tests the second winner
with its own starting offer, even for repeated entries at one site. -/
lemma swap_winner {other : Fin n → ℤ} {u : Fin n → ℝ}
    (hp : Near X 0 T (Free site r) 0 p) (hq : Near X 0 T (Free other u) 0 q)
    (hm : p.MeetsAt q none c) :
    Near X 0 T (Free site r) 0 ((p.restrict (before 0) c).join (q.restrict c (after T))) := by
  have hp' := whole.mp hp.1
  have hq' := whole.mp hq.1
  obtain ⟨hw,he,_⟩ := meet_join (cutting _) hp' hq' hm
  obtain ⟨hz,hf,_⟩ := meet_join (cutting _) hq' hp' (meet_symm hm)
  have rev := near_own hq (whole.mpr hz) hf
  have ep := pay_split hp'.1 c
  rw [hp'.2.1,hp'.2.2] at ep
  have eq := pay_split hq'.1 c
  rw [hq'.2.1,hq'.2.2] at eq
  obtain ⟨_,s,M,hs,hM,hu⟩ := hp
  obtain ⟨i,hi,rfl⟩ := price_iff.mp hs
  refine ⟨whole.mpr hw,_,M,price_iff.mpr ⟨i,hi.trans he.symm,rfl⟩,hM,?_⟩
  rw [pay_join] at rev ⊢
  linarith only [ep,eq,hu,rev]

end TetrominoDeposition.Sh.Upright.Trace.Meet
