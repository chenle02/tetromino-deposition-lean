/-
Le Chen. I10a. Editing a launch, including the exact change on every old subinterval.
P:sh-bar-count, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPathsProofWindow

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.PathProof

open Graphical Shells CuttingPlanarity
open Anchor (pre post axis Span)

variable {n m : Counts} {a b c : Layer} {p q : History} {s t : Time}

variable {i : ℤ}

private def Same (a b : Layer) (q p : History) : Prop :=
  ∀ x, IsLayer none x → x ∈ Icc a b → q.site x = p.site x

private lemma Same.piece {d : Layer} (h : Same a b q p)
    (hq : path m a b q) (hp : path n a b p) (ha : a ≤ c) (hb : d ≤ b) :
    Same c d (q.restrict c d) (p.restrict c d) := by
  intro x hx hi
  rw [site_piece hq.1.2.2.2.1 hi,site_piece hp.1.2.2.2.1 hi]
  exact h x hx ⟨ha.trans hi.1,hi.2.trans hb⟩

private def Extra (m n : Counts) (i : ℤ) (t : Time) : Prop :=
  ∀ j u, ring m j u ↔ ring n j u ∨ (j = i ∧ u = t)

private lemma away (hm : regular m) (hn : regular n) (hi : Extra m n i t)
    (hab : Span a b) (hq : path m a b q) (h : ¬ (a ≤ pre t ∧ post t ≤ b)) :
    path n a b q := by
  refine Anchor.transfer hm hn hab hq ?_
  intro u hu hv
  have ne : u ≠ t := fun e => h (e ▸ And.intro hu hv)
  unfold Extra at hi
  simp only [hi,ne,and_false,or_false]

private lemma on_span (hp : path n a b p) {x} (hx : p.On none x) : x ∈ Icc a b := by
  rw [← hp.2.1,← hp.2.2]
  exact hx.2

private lemma change (hn : regular n) (hm : regular m) (hf : ∀ j, ¬ring n j t)
    (hi : Extra m n i t) (hab : Span a b) (hp : path n a b p) (hq : path m a b q)
    (hs : Same a b q p) :
    pay q = pay p + if a ≤ pre t ∧ post t ≤ b ∧ q.site (pre t) = i then 1 else 0 := by
  by_cases h : a ≤ pre t ∧ post t ≤ b
  case neg =>
    have he := same_trace (away hm hn hi hab hq h) hp hs
    rw [he, ite_eq_right (fun t => h ⟨t.1,t.2.1⟩), add_zero]
  obtain ⟨ha,hb⟩ := h
  have h₀ := Anchor.pre_le_post t
  have c : IsLayer none (pre t) := pre_layer _ _
  have d : IsLayer none (post t) := post_layer _ _
  have hL : Span a (pre t) := ⟨hab.1,c,ha,h₀.trans (Anchor.post_zero t)⟩
  have hR : Span (post t) b := ⟨d,hab.2.1,hb,hab.2.2.2⟩
  have hc : pre t ∈ Icc a b := ⟨ha,h₀.trans hb⟩
  have hd : post t ∈ Icc (pre t) b := ⟨h₀,hb⟩
  obtain ⟨pl,ps,_⟩ := Anchor.cut_path hp c hc
  obtain ⟨ql,qs,_⟩ := Anchor.cut_path hq c hc
  have hs' := hs.piece hq hp ha (le_refl b)
  obtain ⟨pm,pr,pf,pa,_⟩ := Anchor.cut_path ps d hd
  obtain ⟨qm,qr,qf,qa,_⟩ := Anchor.cut_path qs d hd
  have hel := same_trace (away hm hn hi hL ql (fun h => (pre_lt_post _).not_ge h.2)) pl
    (hs.piece hq hp le_rfl hc.2)
  have her := same_trace (away hm hn hi hR qr (fun h => (pre_lt_post _).not_ge h.1)) pr
    (hs'.piece qs ps h₀ le_rfl)
  have hp0 := instant_value hn pm
  rw [ite_eq_right (hf _)] at hp0
  have hq0 := instant_value hm qm
  have hx := (hs' _ d hd)
  have hstart := hs _ c hc
  have heq := qf.trans (hx.trans (pf.symm.trans (hp0.1.trans pa)))
  change _ = p.site (pre t) at heq
  have hstay := heq.trans (hstart.symm.trans qa.symm)
  change _ = q.site (pre t) at qa
  have hpay : pay ((q.restrict (pre t) b).restrict (pre t) (post t)) =
      if q.site (pre t) = i then 1 else 0 := by
    unfold Extra at hi
    simp only [hi,hf,false_or,and_true,qa] at hq0
    split at hq0
    next h =>
      rw [ite_eq_left h]
      have hw := hq0.2
      simp only [hstay,qa,ite_true] at hw
      exact hw
    next h => rw [ite_eq_right h]; exact hq0.2
  rw [pay_split hq (Anchor.on_path hq c hc), pay_split hp (Anchor.on_path hp c hc),
    pay_split qs (Anchor.on_path qs d hd), pay_split ps (Anchor.on_path ps d hd),
    hel,her,hpay,hp0.2]
  simp only [ha,hb,true_and,zero_add]
  ac_rfl

private lemma remove (hn : regular n) (hm : regular m) (hf : ∀ j, ¬ring n j t)
    (hi : Extra m n i t) (hab : Span a b) (ha : a ≤ pre t) (hb : post t ≤ b)
    (hq : path m a b q) (stay : q.site (pre t) = q.site (post t)) :
    ∃ p, path n a b p ∧ Same a b q p := by
  have h₀ := Anchor.pre_le_post t
  have c : IsLayer none (pre t) := pre_layer _ _
  have d : IsLayer none (post t) := post_layer _ _
  obtain ⟨hl,_,he,_⟩ := Anchor.cut_path hq c ⟨ha,h₀.trans hb⟩
  obtain ⟨_,hr,_⟩ := Anchor.cut_path hq d ⟨ha.trans h₀,hb⟩
  have h₁ := away hm hn hi ⟨hab.1,c,ha,h₀.trans (Anchor.post_zero t)⟩ hl
    (fun h => (pre_lt_post _).not_ge h.2)
  have h₂ := away hm hn hi ⟨d,hab.2.1,hb,hab.2.2.2⟩ hr (fun h => (pre_lt_post _).not_ge h.1)
  have hw := Anchor.empty_path hn (hf (q.site (pre t)))
  obtain ⟨hu,huf,ul,_⟩ := Anchor.glue h₁ hw he
  have hf' : _ = q.site (post t) := huf.trans stay
  obtain ⟨hp,_,pl,pr⟩ := Anchor.glue hu h₂ hf'
  refine ⟨_,hp,?_⟩
  intro x hx hix
  rcases le_or_gt x (pre t) with hx'|hx'
  · rw [pl _ (hx'.trans h₀),ul _ hx']
    exact (site_piece hq.1.2.2.2.1 ⟨hix.1,hx'⟩).symm
  · have ht := ((hi i t).mpr (.inr ⟨rfl,rfl⟩)).1.ne'
    have hx'' := ordinary_adjacent (neg_ne_zero.mpr (NNReal.coe_ne_zero.mpr ht)) hx hx'
    rw [pr _ hx'']
    exact (site_piece hq.1.2.2.2.1 ⟨hx'',hix.2⟩).symm

theorem edit : Edit := by
  intro n m hn hm i t hf hi a b hab ha hb
  constructor
  · intro p hp
    obtain ⟨q,hq,he,_⟩ := Anchor.insertStay n m hn hm i t hf hi a b hab ha hb p hp
    have hs : Same a b q p := fun _ hu hv => he _ (Anchor.on_path hp hu hv)
    refine ⟨q,hq,he,?_⟩
    rw [change hn.1 hm.1 hf hi hab hp hq hs,
      hs (pre t) (pre_layer _ _) ⟨ha,(Anchor.pre_le_post _).trans hb⟩]
    simp only [ha,hb,true_and]
  · intro q hq hstay
    obtain ⟨p,hp,hs⟩ := remove hn.1 hm.1 hf hi hab ha hb hq hstay
    refine ⟨p,hp,fun _ hu => (hs _ hu.1 (on_span hq hu)).symm,?_⟩
    intro c d hcd hac hdb
    have hu := restrict_across hq.1 hcd.1 hcd.2.1
      ⟨hq.2.1.trans_le hac,hcd.2.2.1,hdb.trans_eq hq.2.2.symm⟩
    have hv := restrict_across hp.1 hcd.1 hcd.2.1
      ⟨hp.2.1.trans_le hac,hcd.2.2.1,hdb.trans_eq hp.2.2.symm⟩
    rw [change hn.1 hm.1 hf hi hcd hv hu (hs.piece hq hp hac hdb)]
    by_cases h : c ≤ pre t ∧ post t ≤ d
    · rw [site_piece hq.1.2.2.2.1 ⟨h.1,(Anchor.pre_le_post _).trans h.2⟩]
    · rw [ite_eq_right (fun s => h ⟨s.1,s.2.1⟩), ite_eq_right (fun s => h ⟨s.1,s.2.1⟩)]

end TetrominoDeposition.Sh.Upright.PathProof
