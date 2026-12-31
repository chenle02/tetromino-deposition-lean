/-
Le Chen. I10a. Exchange with fixed starting offers, then first reversal as in
Sh/Anchor/Extremes.lean. P:sh-bar-count, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofMaxima

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof

open Graphical Shells CuttingPlanarity
open Anchor (pre post axis Span)

variable {n m : Counts} {a b c : Layer} {p q : History} {s t : Time}

variable {k j : ℕ} {A : Tickets k} {B : Tickets j} {r : Bool}

/-- A swap leaves the two starting offers in place. If the first
path lost value, the second would improve, with either list of prices. -/
lemma exchange_win (hn : good n) (hab : Span a b)
    (hp : contender n a b (price false A) 0 p) (hq : contender n a b (price false B) 0 q)
    (hm : p.MeetsAt q none c) :
    contender n a b (price false A) 0 ((p.restrict a c).join (q.restrict c b)) := by
  obtain ⟨hu,hv,he⟩ := exchange hn hab hp.1 hq.1 hm
  have hs := (meet_join (cutting _) hp.1 hq.1 hm).2.1
  have hs' := (meet_join (cutting _) hq.1 hp.1 (meet_symm hm)).2.1
  obtain ⟨_,v,hp',h₁⟩ := wins_iff.mp hp
  obtain ⟨_,w,hq',h₂⟩ := wins_iff.mp hq
  obtain ⟨i,hi,rfl⟩ := free_iff.mp hp'
  obtain ⟨j,hj,rfl⟩ := free_iff.mp hq'
  have hle := le_of_add_le_add_left (h₂.2 ⟨_,hv,free_iff.mpr ⟨j,hs'.trans hj,rfl⟩⟩)
  have hf := (free_iff (A := A)).mpr ⟨i,hs.trans hi,rfl⟩
  refine wins_iff.mpr ⟨hu,_,hf,⟨_,hu,hf⟩,?_⟩
  intro s h
  apply (h₁.2 h).trans
  apply add_le_add_right
  apply le_of_add_le_add_right (a := pay q)
  exact he.symm.le.trans (add_le_add le_rfl hle)

lemma extreme_exists (hn : good n) (hab : Span a b) (r : Bool) (A : Tickets k) (hk : 0 < k) :
    ∃ p, extreme n a b (price false A) r p := by
  have hf : {p | contender n a b (price false A) 0 p}.Finite :=
    (offered_finite hn a b false A).subset (by
      rintro p ⟨hp,v,_,hv,_⟩
      exact ⟨hp,v,hv⟩)
  obtain ⟨M,hM⟩ := free_max hn hab A hk
  obtain ⟨u,hu,hv⟩ := hM.1
  obtain ⟨p,hp,hmax⟩ := exists_preferred r a b hf ⟨u,wins_iff.mpr ⟨hu,M,hv,hM⟩⟩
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
    obtain ⟨t,ht,hl,hb,hm,lt⟩ := first_reversal (Anchor.axis_regular hn.1) h₁ h₂ hs ha h
    exact hmax _ (exchange_win hn hab hp hq hm) (prefer_switch h₁ h₂ ht hl hb hm lt)
  · simp only [ite_true,not_le,not_lt] at h hs
    obtain ⟨t,ht,hl,hb,hm,lt⟩ := first_reversal (Anchor.axis_regular hn.1) h₂ h₁ hs ha h
    exact hmax _ (exchange_win hn hab hp hq (meet_symm hm))
      (prefer_switch h₁ h₂ ht hl hb (meet_symm hm) lt)

lemma tail_order (hn : good n) (hab : Span a b)
    (hp : extreme n a b (price false A) r p) (hq : contender n a b (price false B) 0 q)
    (hm : p.MeetsAt q none c) {d : Layer} (hd : IsLayer none d) (hw : d ∈ Icc c b) :
    if r then q.site d ≤ p.site d else p.site d ≤ q.site d := by
  have hv := exchange_win hn hab hp.1 hq hm
  have ho : p.On none d := ⟨hd,hm.1.2.1.trans hw.1,hw.2.trans_eq hp.1.1.2.2.symm⟩
  have hle := hp.2 _ hv d ho
  rw [(meet_join (cutting _) hp.1.1 hq.1 hm).2.2.2.2 d hw] at hle
  exact hle

lemma tail_eq (hn : good n) (hab : Span a b)
    (hp : extreme n a b (price false A) r p) (hq : extreme n a b (price false B) r q)
    (hm : p.MeetsAt q none c) {d : Layer} (hd : IsLayer none d) (hw : d ∈ Icc c b) :
    p.site d = q.site d := by
  have h₁ := tail_order hn hab hp hq.1 hm hd hw
  have h₂ := tail_order hn hab hq hp.1 (meet_symm hm) hd hw
  cases r
  · exact le_antisymm h₁ h₂
  · exact le_antisymm h₂ h₁

theorem extremes : Extremes := by
  intro n hn a b hab r k A hk
  refine ⟨extreme_exists hn hab r A hk,?_⟩
  intro j B p q hp hq
  have h₁ := hp.1.1
  have h₂ := hq.1.1
  constructor
  · intro hs c hc
    obtain ⟨_,_,_,hp',_⟩ := hp.1
    obtain ⟨_,_,_,hq',_⟩ := hq.1
    obtain ⟨i,hi,_⟩ := free_iff.mp hp'
    obtain ⟨j,hj,_⟩ := free_iff.mp hq'
    have hstart : p.start ≤ q.start := by rw [hi,hj]; exact (hs i j).le
    by_contra! h
    obtain ⟨t,_,_,hb,hm,lt⟩ := first_reversal (Anchor.axis_regular hn.1) h₁ h₂ hstart
      (h₁.2.1.symm.trans_le hc.2.1) h
    exact lt.ne (tail_eq hn hab hp hq hm (post_layer none t)
      ⟨(pre_lt_post t).le,hb⟩).symm
  · intro c hm
    have hi : c ∈ Icc a b := ⟨h₁.2.1.symm.trans_le hm.1.2.1,hm.1.2.2.trans_eq h₁.2.2⟩
    refine same_trace (Anchor.cut_path h₁ hm.1.1 hi).2.1 (Anchor.cut_path h₂ hm.1.1 hi).2.1 ?_
    intro d hd hw
    rw [site_piece h₁.1.2.2.2.1 hw,site_piece h₂.1.2.2.2.1 hw]
    exact tail_eq hn hab hp hq hm hd hw

end TetrominoDeposition.Sh.Upright.PathProof
