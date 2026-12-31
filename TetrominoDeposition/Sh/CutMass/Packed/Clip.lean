/- Le Chen. A4. From Shells/Count/Exc{Loss,Clip}. Closed insertion band and square payments
for every decision. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Decompose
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

variable {X : AxisZ} {v W L u b y : ℝ} {i j k : ℤ} {p : History}

def Loss (X : AxisZ) (v W L u b y : ℝ) : Prop :=
  ∀ q, Shells.Common.Segment u b y (3*W) X q →
    W ≤ |(q.displacement:ℝ)| → gain v q ≤ -4*L

lemma loss_left (hw : 2 ≤ W) (hd : Loss X v W L u b y)
    (hp : Portion X u b p) (hc : p.Confined none (siteWindow y (3*W)))
    (hi : p.start ∈ siteWindow y (W+1)) (hk : k ∉ siteWindow y (3*W))
    (hs : |(k:ℝ)-p.finish| ≤ 1) : gain v p ≤ -4*L ∧ p.finish ∈ siteWindow y (4*W) := by
  refine ⟨hd p ⟨hp.1,hp.2.1,hp.2.2,hc⟩ ?_,wide hw ?_⟩
  · rw [History.displacement,Int.cast_sub]
    exact edge_distance hw hi hk hs
  · exact hc _ ⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩

lemma loss_right (h : Cutting X) (hw : 2 ≤ W) (hd : Loss X v W L u b y)
    (hp : Portion X u b p) (hc : p.Confined none (siteWindow y (3*W)))
    (hj : p.finish ∈ siteWindow y (W+1)) (hk : k ∉ siteWindow y (3*W))
    (hs : |(k:ℝ)-p.start| ≤ 1) : gain v p ≤ -4*L ∧ p.start ∈ siteWindow y (4*W) := by
  refine ⟨hd p ⟨hp.1,hp.2.1,hp.2.2,hc⟩ ?_,wide hw ?_⟩
  · rw [History.displacement,Int.cast_sub,abs_sub_comm]
    exact edge_distance hw hj hk hs
  · rw [splice_start h hp.1]
    exact hc _ ⟨hp.1.1,le_rfl,hp.1.2.2.1⟩

variable {Y : AxisZ}

lemma clip_left (hx : Cutting X) (hy : Cutting Y) (hw : 2 ≤ W)
    (hd : Loss Y v W L u b y) (hp : Portion Y u b p) (ho : p.Valid X none)
    (hi : p.start ∈ siteWindow y (W+1)) (hj : p.finish ∉ siteWindow y (3*W)) :
    ∃ q, Portion X u b q ∧ q.last = p.last ∧ q.finish = p.finish ∧
      q.start ∈ siteWindow y (4*W) ∧ gain v p ≤ gain v q - 4*L := by
  obtain ⟨t,hl,hr,hk,hc⟩ := first_exit hy hp.1 (Shells.Count.Exc.near hw hi) hj
  have ha : p.On none (before t) :=
    ⟨.inl rfl,hl,(splice_before_lt_after t).le.trans hr⟩
  have hx' : Portion X u b p := ⟨ho,hp.2⟩
  obtain ⟨hq,hq₁,hq₂⟩ := hx'.right hx ha
  obtain ⟨hf,hf₁,hf₂⟩ := hp.left hy ha
  obtain ⟨hb,hw'⟩ := loss_left hw hd hf hc (hf₁.symm ▸ hi) hk (by
    rw [hf₂]
    exact Shells.Count.Exc.step hy hp.1 hl hr)
  refine ⟨_,hq,rfl,hq₂,?_,?_⟩
  · rw [hq₁,← hf₂]
    exact hw'
  · rw [add_cut hy hp.1 ha v]
    linarith only [hb]

lemma clip_right (hx : Cutting X) (hy : Cutting Y) (hw : 2 ≤ W)
    (hd : Loss Y v W L u b y) (hp : Portion Y u b p) (ho : p.Valid X none)
    (hi : p.start ∉ siteWindow y (3*W)) (hj : p.finish ∈ siteWindow y (W+1)) :
    ∃ q, Portion X u b q ∧ q.first = p.first ∧ q.start = p.start ∧
      q.finish ∈ siteWindow y (4*W) ∧ gain v p ≤ gain v q - 4*L := by
  obtain ⟨t,hl,hr,hk,hc⟩ := last_entry hy hp.1 hi (Shells.Count.Exc.near hw hj)
  have ha : p.On none (after t) :=
    ⟨.inr (.inl rfl),hl.trans (splice_before_lt_after t).le,hr⟩
  have hx' : Portion X u b p := ⟨ho,hp.2⟩
  obtain ⟨hq,hq₁,hq₂⟩ := hx'.left hx ha
  obtain ⟨hf,hf₁,hf₂⟩ := hp.right hy ha
  obtain ⟨hb,hw'⟩ := loss_right hy hw hd hf hc (hf₂.symm ▸ hj) hk (by
    rw [hf₁,abs_sub_comm]
    exact Shells.Count.Exc.step hy hp.1 hl hr)
  refine ⟨_,hq,rfl,hq₁,?_,?_⟩
  · rw [hq₂,← hf₁]
    exact hw'
  · rw [add_cut hy hp.1 ha v]
    linarith only [hb]

end Exc

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
