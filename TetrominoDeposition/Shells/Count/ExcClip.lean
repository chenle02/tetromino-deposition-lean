/-
Le Chen. Cut an old crossing at its inner boundary layer. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.ExcLoss

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ Tag)
open Diameter (splice_restrict splice_start splice_before_lt_after)

namespace Exc

variable {X Y : AxisZ} {v W L u b y : ℝ} {p : History}

lemma clip_left (hx : Cutting X) (hy : Cutting Y) (hw : 2 ≤ W)
    (hd : Loss Y v W L u b y) (hp : Portion Y u b p) (ho : p.Valid X none)
    (hi : p.start ∈ siteWindow y (W+1)) (hj : p.finish ∉ siteWindow y (3*W)) :
    ∃ q, Portion X u b q ∧ q.last = p.last ∧ q.finish = p.finish ∧
      q.start ∈ siteWindow y (4*W) ∧ p.centered v ≤ q.centered v - 4*L := by
  obtain ⟨t,hl,hr,hk,hc⟩ := first_exit hy hp.1 (near hw hi) hj
  have ha : p.On none (before t) :=
    ⟨.inl rfl,hl,(splice_before_lt_after t).le.trans hr⟩
  have hx' : Portion X u b p := ⟨ho,hp.2⟩
  obtain ⟨hq,hq₁,hq₂⟩ := hx'.right hx ha
  obtain ⟨hf,hf₁,hf₂⟩ := hp.left hy ha
  obtain ⟨hb,hw'⟩ := loss_left hw hd hf hc (hf₁.symm ▸ hi) hk (by
    rw [hf₂]
    exact step hy hp.1 hl hr)
  refine ⟨_,hq,rfl,hq₂,?_,?_⟩
  · rw [hq₁,← hf₂]
    exact hw'
  · rw [add_cut hy hp.1 ha v]
    linarith only [hb]

lemma clip_right (hx : Cutting X) (hy : Cutting Y) (hw : 2 ≤ W)
    (hd : Loss Y v W L u b y) (hp : Portion Y u b p) (ho : p.Valid X none)
    (hi : p.start ∉ siteWindow y (3*W)) (hj : p.finish ∈ siteWindow y (W+1)) :
    ∃ q, Portion X u b q ∧ q.first = p.first ∧ q.start = p.start ∧
      q.finish ∈ siteWindow y (4*W) ∧ p.centered v ≤ q.centered v - 4*L := by
  obtain ⟨t,hl,hr,hk,hc⟩ := last_entry hy hp.1 hi (near hw hj)
  have ha : p.On none (after t) :=
    ⟨.inr (.inl rfl),hl.trans (splice_before_lt_after t).le,hr⟩
  have hx' : Portion X u b p := ⟨ho,hp.2⟩
  obtain ⟨hq,hq₁,hq₂⟩ := hx'.left hx ha
  obtain ⟨hf,hf₁,hf₂⟩ := hp.right hy ha
  obtain ⟨hb,hw'⟩ := loss_right hy hw hd hf hc (hf₂.symm ▸ hj) hk (by
    rw [hf₁,abs_sub_comm]
    exact step hy hp.1 hl hr)
  refine ⟨_,hq,rfl,hq₁,?_,?_⟩
  · rw [hq₂,← hf₁]
    exact hw'
  · rw [add_cut hy hp.1 ha v]
    linarith only [hb]

end Exc

end TetrominoDeposition.Shells.Count
