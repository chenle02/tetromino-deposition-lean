/- Le Chen. A4. A rise bound for each maximum controls all the other passing centres. -/
module

public import TetrominoDeposition.Sh.CutMass.Packed.Retain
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

variable {n m : Counts} {d : Data} {p : History}
  {K J v r : ℝ} {S : Scales} {z : Point} {A : Sources}

lemma keep_one (hn : regular n) (hm : good m) (keep : ∀ i t, ring n i t → ring m i t)
    (hr : 0 < r) (hz : Inside d r z) (hw : K*S.W r ≤ J*S.W r) (hb : K*S.B r ≤ J*S.B r)
    (rise : value m d v A + 2*(K*S.B r) ≤ value n d v A + J*S.B r)
    (h : AtCentre S d n v K r z.1 z.2 A p) :
    ∃ q, AtCentre S d m v J r z.1 z.2 A q ∧ Trace (pre d.T) (post 0) p q := by
  obtain ⟨⟨hp,_,⟨i,hi₀,rfl⟩,h0,hs⟩,hc,hl,he⟩ := h
  obtain ⟨q,hq,ht,hq₀,_,hv⟩ := replay hn hm.1 keep hp le_rfl
  have hm' : A.offer i + pay q ≤ Vacancy.maximum m d.T A :=
    (Site.maximum_eq hm A d.T).2 ⟨_,hq,i,hq₀.trans hi₀,rfl⟩
  unfold value at rise
  refine ⟨q,⟨⟨hq,_,⟨i,hq₀.trans hi₀,rfl⟩,sub_nonneg.mpr hm',?_⟩,?_,?_,?_⟩,ht⟩
  · linarith only [rise,hv,hs,h0]
  · intro t h t'
    rw [ht.face t t']
    exact (hc t h t').trans hw
  · obtain ⟨ha,hc,hb',_⟩ := room hr hz
    have hmid := middle_increase hn hm.1 keep (Site.full_span d.T) hp hq ht
      (layer_on _ _ false).1 (layer_on _ _ false).1 ha hc hb'
    change pay (p.restrict (lo d z r) (hi d z r)) - v*(4*r) ≤ K*S.B r at hl
    change pay (q.restrict (lo d z r) (hi d z r)) - v*(4*r) ≤ J*S.B r
    unfold lo hi at hl ⊢
    linarith only [hmid,rise,hl,hs,hm']
  · intro t h e k hk
    rw [ht.face _ false,ht.face _ false]
    exact ⟨connect_mono hn hm.1 keep (layer_on _ _ e).2.2 hw hb (he t h e k hk).1,
      connect_mono hn hm.1 keep (layer_on _ _ false).2.2 hw hb (he t h e k hk).2⟩

lemma keep_other (hn : regular n) (hm : good m) (keep : ∀ i t, ring n i t → ring m i t)
    (hr : 0 < r) (hw : K*S.W r ≤ J*S.W r) (hb : K*S.B r ≤ J*S.B r)
    (ha : value m d v d.A + 2*(K*S.B r) ≤ value n d v d.A + J*S.B r)
    (hb' : value m d v d.right + 2*(K*S.B r) ≤ value n d v d.right + J*S.B r)
    (h : Candidate S d n v K r z) : Candidate S d m v J r z := by
  obtain ⟨hz,p,q,hp,hq,hs⟩ := h
  obtain ⟨p',hp',ht⟩ := keep_one hn hm keep hr hz hw hb ha hp
  obtain ⟨q',hq',ht'⟩ := keep_one hn hm keep hr hz hw hb hb' hq
  exact ⟨hz,p',q',hp',hq',(apart_iff hp'.1.1 hq'.1.1).mpr
    (keep_separate hp.1.1 hq.1.1 hp'.1.1 ht ht' ((apart_iff hp.1.1 hq.1.1).mp hs))⟩

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Packed
