/-
Le Chen. I12c. Restriction, padding, and the empty terminal face. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Gradients.Layers

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set Filter
open scoped NNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Cuts.Gradient

open Graphical (Counts Time good Clocks)
open Shells
open Shells.Variables (Scales)
open Anchor (pre post Span)
open Witness (Datum)

universe u

variable {n : Counts} {a b c : Layer} {i j x y : ℤ} {d : Data} {S : Scales}
  {p q : History} {H t : Time} {v K R L : ℝ}

lemma split_at (U : UprightPaths.{u}) (hn : good n) (hp : path n a b p)
    (hl : IsLayer none c) (hc : c ∈ Icc a b) :
    path n a c (p.restrict a c) ∧ path n c b (p.restrict c b) ∧
    (p.restrict a c).start = p.start ∧ (p.restrict a c).finish = p.site c ∧
    (p.restrict c b).finish = p.finish ∧
    pay (p.restrict a c) + pay (p.restrict c b) = pay p := by
  obtain ⟨hp,rfl,rfl⟩ := hp
  have hh := (U.geometry.2 n hn).1
  obtain ⟨hl',h₁⟩ := hh.1 p none hp _ _ hp.1 hl ⟨le_rfl,hc⟩
  obtain ⟨hr',h₂⟩ := hh.1 p none hp _ _ hl hp.2.1 ⟨hc.1,hc.2,le_rfl⟩
  refine ⟨hl',hr',CuttingPlanarity.site_initial hp,h₁ c ⟨hc.1,le_rfl⟩,
    h₂ _ ⟨hc.2,le_rfl⟩,?_⟩
  have e := congrArg pay (hh.2.1 p none hp c ⟨hl,hc⟩)
  rw [pay,U.join,Int.cast_add,add_div] at e
  exact e

lemma at_zero (U : UprightPaths.{u}) (hn : good n) (hp : path n (pre 0) (post 0) p) :
    p.finish = p.start ∧ pay p = 0 := by
  have h : (p.finish,pay p) ∈ outcomes (Anchor.axis n) none (pre 0) (post 0) p.start :=
    ⟨p,hp,rfl,rfl⟩
  rw [(U.agreement n hn).1,ite_eq_right (fun hr => (lt_irrefl _ hr.1))] at h
  exact Prod.mk.inj h

lemma pad (U : UprightPaths.{u}) (hn : good n) (h : Span a b) (hp : path n b c p) :
    ∃ q, path n a c q ∧ q.start = p.start ∧ pay p ≤ pay q := by
  obtain ⟨r,hr,hs,he⟩ := idle hn h p.start
  obtain ⟨hj,hj',_,hj''⟩ := join U hn hr hp he
  exact ⟨_,hj,hj'.trans hs,hj''.symm ▸ le_add_of_nonneg_left (nonneg U hn h hr)⟩

lemma agrees (U : UprightPaths.{u}) (hn : good n)
    (hb : BestPay n (pre t) (post 0) i v) : v = Witness.cont n t i := by
  obtain ⟨p,hp,hi,he,hb'⟩ := Witness.rest U hn t i
  apply le_antisymm
  · obtain ⟨q,hq,hx,rfl⟩ := hb.1
    obtain ⟨hf,hl,hs,_,_,ha⟩ := split_at U hn hq (c := pre 0) (.inl rfl)
      ⟨(pre_span bot_le).2.2.1,(terminal 0).2.2.1⟩
    rw [(at_zero U hn hl).2,add_zero] at ha
    rw [← ha,← he]
    exact hb' _ hf (hs.trans hx)
  · obtain ⟨q,hq,hx,_⟩ := idle hn (terminal 0) p.finish
    obtain ⟨hj,hs,_,ha⟩ := join U hn hp hq hx.symm
    rw [← he,← add_zero (pay p),← (at_zero U hn hq).2,← ha]
    exact hb.2 ⟨_,hj,hs.trans hi,rfl⟩

lemma reach (U : UprightPaths.{u}) (hn : good n) {M J : ℝ} (hs : d.Sizes n M J)
    (h : Span (pre d.H) c) (hp : path n (pre d.H) c p) (hx : d.starts p.start) :
    |(p.finish:ℝ)| ≤ M := by
  rcases le_total c (pre 0) with hc|hc
  · obtain ⟨q,hq,hx',_⟩ := idle hn ⟨h.2.1,.inl rfl,hc,(terminal 0).2.2.1⟩ p.finish
    obtain ⟨hj,hj',_,_⟩ := join U hn hp hq hx'.symm
    refine hs.1.2 ⟨_,hj,hj'.symm ▸ hx,c,⟨h.2.1,hj.2.1.trans_le h.2.2.1,hc.trans_eq hj.2.2.symm⟩,?_⟩
    have he := CuttingPlanarity.join_right hp.1 hq.1 (hp.2.2.trans hq.2.1.symm) hx'.symm hq.2.1.le
    have hh : q.site c = p.finish :=
      (congrArg q.site hq.2.1.symm).trans ((CuttingPlanarity.site_initial hq.1).trans hx')
    rw [he,hh]
  have he : c = pre 0 ∨ c = post 0 := by
    have ht := (time_mono hc).antisymm (time_mono (b := post 0) h.2.2.2)
    rcases h.2.1 with h|h|h
    · exact .inl (h.trans (congrArg before ht.symm))
    · exact .inr (h.trans (congrArg after ht.symm))
    exact (h.1 rfl).elim
  rcases he with rfl|rfl
  · exact hs.1.2 ⟨_,hp,hx,p.last,⟨hp.1.2.1,hp.1.2.2.1,le_rfl⟩,rfl⟩
  obtain ⟨hf,hl,hx',he₀,he',_⟩ := split_at U hn hp (c := pre 0) (.inl rfl)
    ⟨(pre_span bot_le).2.2.1,(terminal 0).2.2.1⟩
  rw [← he',(at_zero U hn hl).1]
  exact hs.1.2 ⟨_,hf,hx'.symm ▸ hx,pre 0,⟨.inl rfl,hf.1.2.2.1,hf.2.2.ge⟩,
    by change |(p.site (pre 0) : ℝ)| = |((p.restrict (pre d.H) (pre 0)).finish : ℝ)|; rw [he₀]⟩

end TetrominoDeposition.Sh.Upright.Cuts.Gradient
