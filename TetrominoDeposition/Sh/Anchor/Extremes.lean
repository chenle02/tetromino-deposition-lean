/- Le Chen. First improvements for finite offers with one point per decision. -/
module

public import TetrominoDeposition.Sh.Anchor.Lists
public import TetrominoDeposition.Shells.CuttingPlanarity.Continuation

@[expose] public section
noncomputable section

open MeasureTheory Set Function
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Anchor
open Graphical Shells CuttingPlanarity

variable {n m : Counts} {a b c : Layer} {p q : History}

variable {A B : Sources} {r : Bool}

def wins (n : Counts) (A : Sources) (a b : Layer) (p : History) : Prop :=
  path n a b p ∧ ∃ v, fromList A p v ∧ IsGreatest (totals n A a b) v

/-- Both swaps are admissible. Maximality for the other list forces
the first swap to preserve its original value. -/
lemma exchange (hn : good n) (hab : Span a b)
    (hp : wins n A a b p) (hq : wins n B a b q) (hm : p.MeetsAt q none c) :
    wins n A a b ((p.restrict a c).join (q.restrict c b)) := by
  obtain ⟨hu,hv,he⟩ := ((geometry n hn).2 a b hab).2 p q hp.1 hq.1 |>.2 c hm
  have hs := (meet_join (cutting _) hp.1 hq.1 hm).2.1
  have hs' := (meet_join (cutting _) hq.1 hp.1 (meet_symm hm)).2.1
  obtain ⟨_,⟨i,hi,rfl⟩,h₁⟩ := hp.2
  obtain ⟨_,⟨j,hj,rfl⟩,h₂⟩ := hq.2
  refine ⟨hu,_,⟨i,hs.trans hi,rfl⟩,⟨_,hu,i,hs.trans hi,rfl⟩,?_⟩
  have hle := le_of_add_le_add_left (h₂.2 ⟨_,hv,j,hs'.trans hj,rfl⟩)
  intro v h
  apply (h₁.2 h).trans
  apply add_le_add_right
  apply le_of_add_le_add_right (a := pay q)
  exact he.symm.le.trans (add_le_add le_rfl hle)

lemma extreme_exists (hn : good n) (hab : Span a b) (r : Bool) (A : Sources) :
    ∃ p, extreme n A a b r p := by
  have hf : {p | wins n A a b p}.Finite := (offered_finite hn A a b).subset (by
    rintro p ⟨hp,v,hv,_⟩
    exact ⟨hp,v,hv⟩)
  obtain ⟨M,hM⟩ := totals_max hn A hab
  obtain ⟨u,hu,hv⟩ := hM.1
  obtain ⟨p,hp,hmax⟩ := exists_preferred r a b hf ⟨u,hu,M,hv,hM⟩
  refine ⟨p,hp,?_⟩
  intro q hq c hc
  by_contra h
  have h₁ := hp.1
  have h₂ := hq.1
  have ha := h₁.2.1.symm.trans_le hc.2.1
  by_cases hs : if r then p.start < q.start else q.start < p.start
  · exact hmax q hq (prefer_start h₁ h₂ hs)
  cases r
  · simp only [Bool.false_eq_true,ite_false,not_le,not_lt] at h hs
    obtain ⟨t,ht,hl,hb,hm,lt⟩ := first_reversal (axis_regular hn.1) h₁ h₂ hs ha h
    exact hmax _ (exchange hn hab hp hq hm) (prefer_switch h₁ h₂ ht hl hb hm lt)
  · simp only [ite_true,not_le,not_lt] at h hs
    obtain ⟨t,ht,hl,hb,hm,lt⟩ := first_reversal (axis_regular hn.1) h₂ h₁ hs ha h
    exact hmax _ (exchange hn hab hp hq (meet_symm hm))
      (prefer_switch h₁ h₂ ht hl hb (meet_symm hm) lt)

lemma tail_order (hn : good n) (hab : Span a b)
    (hp : extreme n A a b r p) (hq : wins n B a b q) (hm : p.MeetsAt q none c)
    {d : Layer} (hd : IsLayer none d) (hw : d ∈ Icc c b) :
    if r then q.site d ≤ p.site d else p.site d ≤ q.site d := by
  have hv := exchange hn hab hp.1 hq hm
  have ho : p.On none d := ⟨hd,hm.1.2.1.trans hw.1,hw.2.trans_eq hp.1.1.2.2.symm⟩
  have hle := hp.2 _ hv d ho
  rw [(meet_join (cutting _) hp.1.1 hq.1 hm).2.2.2.2 d hw] at hle
  exact hle

lemma tail_eq (hn : good n) (hab : Span a b)
    (hp : extreme n A a b r p) (hq : extreme n B a b r q) (hm : p.MeetsAt q none c)
    {d : Layer} (hd : IsLayer none d) (hw : d ∈ Icc c b) : p.site d = q.site d := by
  have h₁ := tail_order hn hab hp hq.1 hm hd hw
  have h₂ := tail_order hn hab hq hp.1 (meet_symm hm) hd hw
  split at h₁ <;> split at h₂ <;> first | contradiction | exact le_antisymm h₁ h₂ |
    exact le_antisymm h₂ h₁

theorem extremes : Extremes := by
  intro n hn a b hab r A
  refine ⟨extreme_exists hn hab r A,?_⟩
  intro B p q hp hq
  have h₁ := hp.1.1
  have h₂ := hq.1.1
  constructor
  · intro hs c hc
    obtain ⟨_,⟨i,hi,_⟩,_⟩ := hp.1.2
    obtain ⟨_,⟨j,hj,_⟩,_⟩ := hq.1.2
    have hstart : p.start ≤ q.start := by rw [hi,hj]; exact (hs i j).le
    by_contra! h
    obtain ⟨t,_,_,hb,hm,lt⟩ := first_reversal (axis_regular hn.1) h₁ h₂ hstart
      (h₁.2.1.symm.trans_le hc.2.1) h
    exact lt.ne (tail_eq hn hab hp hq hm (post_layer none t)
      ⟨(CuttingPlanarity.pre_lt_post t).le,hb⟩).symm
  · intro c hm
    have hi : c ∈ Icc a b := ⟨h₁.2.1.symm.trans_le hm.1.2.1,hm.1.2.2.trans_eq h₁.2.2⟩
    refine same_trace (cut_path h₁ hm.1.1 hi).2.1 (cut_path h₂ hm.1.1 hi).2.1 ?_
    intro d hd hw
    rw [site_piece h₁.1.2.2.2.1 hw,site_piece h₂.1.2.2.2.1 hw]
    exact tail_eq hn hab hp hq hm hd hw

end TetrominoDeposition.Sh.Anchor
