/- Le Chen. A4. Replay connections and control other tests after a bounded increase in the two optima. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Replay
public import TetrominoDeposition.Sh.CutMass.Packed.Multiplicity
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

open Shells.CuttingPlanarity (site_piece)

variable {n m : Counts} {d : Data} {p q p' q' : History} {a b : Layer}
  {i k y : ℤ} {K J v r R H R' H' t : ℝ} {S : Scales} {z : Point} {A : Sources}

lemma layer_on (d : Data) (t : ℝ) (e : Bool) :
    IsLayer none (atLayer d t e) ∧ atLayer d t e ∈ Icc (pre d.T) (post 0) := by
  have h := span_pre (t := d.T) (s := d.T - t.toNNReal) tsub_le_self
  cases e
  · exact ⟨h.2.1,h.2.2⟩
  · exact ⟨(span_instant _).2.1,h.2.2.1.trans (pre_le_post _),post_zero _⟩

lemma Trace.face (he : Trace (pre d.T) (post 0) p q) (t : ℝ) (e : Bool) :
    q.site (atLayer d t e) = p.site (atLayer d t e) :=
  he _ (layer_on d t e).1 (layer_on d t e).2

lemma connect_mono (hn : regular n) (hm : regular m) (keep : ∀ i t, ring n i t → ring m i t)
    (hb : b ≤ post 0) (hR : R ≤ R') (hH : H ≤ H') (h : Connect n v R H y a b i k) :
    Connect m v R' H' y a b i k := by
  obtain ⟨p,hp,hi,hk,hv,hw⟩ := h
  obtain ⟨q,hq,he,hi',hk',hh⟩ := replay hn hm keep hp hb
  refine ⟨q,hq,hi'.trans hi,hk'.trans hk,by linarith only [hv,hH,hh],?_⟩
  rintro c ⟨hc,hc'⟩
  rw [hq.2.1,hq.2.2] at hc'
  rw [he c hc hc']
  exact (hw _ (on_path hp hc hc')).trans hR

lemma apart_iff (hp : path n (pre d.T) (post 0) p) (hq : path n (pre d.T) (post 0) q) :
    (p.restrict (pre d.T) (atLayer d t false)).Apart
      (q.restrict (pre d.T) (atLayer d t false)) none ↔ Separate d t p q := by
  have hu := (layer_on d t false).2.2
  constructor
  · intro h c hc hm
    have hh : c ∈ Icc (pre d.T) (atLayer d t false) := ⟨hp.2.1.symm.trans_le hm.1.2.1,hc⟩
    exact h c ⟨⟨hm.1.1,hh⟩,⟨hm.1.1,hh⟩,by
      rw [site_piece hp.1.2.2.2.1 hh,site_piece hq.1.2.2.2.1 hh,hm.2.2]⟩
  · intro h c hm
    have hh : c ∈ Icc (pre d.T) (atLayer d t false) := hm.1.2
    have hh' := show c ∈ Icc (pre d.T) (post 0) from ⟨hh.1,hh.2.trans hu⟩
    refine h c hh.2 ⟨on_path hp hm.1.1 hh',on_path hq hm.1.1 hh',?_⟩
    rw [← site_piece hp.1.2.2.2.1 hh,← site_piece hq.1.2.2.2.1 hh]
    exact hm.2.2

lemma keep_separate (hp : path n (pre d.T) (post 0) p) (hq : path n (pre d.T) (post 0) q)
    (hp' : path m (pre d.T) (post 0) p')
    (he : Trace (pre d.T) (post 0) p p') (he' : Trace (pre d.T) (post 0) q q')
    (hs : Separate d t p q) : Separate d t p' q' := by
  intro c hc h
  have ha := h.1.2
  rw [hp'.2.1,hp'.2.2] at ha
  refine hs c hc ⟨on_path hp h.1.1 ha,on_path hq h.1.1 ha,?_⟩
  rw [← he c h.1.1 ha,← he' c h.1.1 ha,h.2.2]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
