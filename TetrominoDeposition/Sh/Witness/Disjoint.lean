/-
Le Chen. T:sh-order, I12c. Exchange at any putative meeting contradicts strict labels.
Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Witness.Optimal
public import TetrominoDeposition.Sh.Witness.Labels

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Witness

open Graphical Shells
open Anchor (pre)
open Bar (edgeMarks pval hMax)
open Ages.Insert (addRing)

universe u

variable {n : Counts} {r H s t : Time} {l : Ordered.Offers} {x y z i : ℤ}
  {d : Datum} {a b j K R L : ℝ}

open CuttingPlanarity (site_initial join_right)

lemma span (h : s < t) : Anchor.Span (pre t) (pre s) := by
  refine ⟨.inl rfl,.inl rfl,Prod.Lex.le_iff.mpr (.inl (neg_lt_neg (NNReal.coe_lt_coe.mpr h))),
    Prod.Lex.le_iff.mpr ?_⟩
  rcases lt_or_eq_of_le (show (0:Time) ≤ s from bot_le) with hs | hs
  · exact .inl (neg_lt_neg (NNReal.coe_lt_coe.mpr hs))
  subst s
  exact .inr ⟨rfl,Fin.zero_le _⟩

lemma crossed (U : UprightPaths.{u}) (hq : d.Quiet) {p q : History}
    (hp : path d.m (pre d.H) (pre d.r) p) (ht : path d.m (pre d.H) (pre d.r) q)
    {c} (hc : p.MeetsAt q none c) :
    ∃ e f, path d.m (pre d.H) (pre d.r) e ∧ path d.m (pre d.H) (pre d.r) f ∧
      e.start = p.start ∧ f.start = q.start ∧ e.finish = q.finish ∧ f.finish = p.finish ∧
      pay e + pay f = pay p + pay q := by
  obtain ⟨cut,hg⟩ := U.geometry.2 d.m hq.1
  have sp := span (cut_range hq).2
  have edge (p q : History) (hp : path d.m (pre d.H) (pre d.r) p)
      (ht : path d.m (pre d.H) (pre d.r) q) (hc : p.MeetsAt q none c) :
      let e := (p.restrict (pre d.H) c).join (q.restrict c (pre d.r))
      e.start = p.start ∧ e.finish = q.finish := by
    have hx := hc.1.2
    have hy := hc.2.1.2
    rw [hp.2.1,hp.2.2] at hx
    rw [ht.2.1,ht.2.2] at hy
    obtain ⟨hp',hp''⟩ := cut.1 p none hp.1 _ _ sp.1 hc.1.1
      (show p.Within (pre d.H) c from ⟨hp.2.1.le,hx.1,hx.2.trans_eq hp.2.2.symm⟩)
    obtain ⟨hq',hq''⟩ := cut.1 q none ht.1 _ _ hc.1.1 sp.2.1
      (show q.Within c (pre d.r) from ⟨ht.2.1.trans_le hy.1,hy.2,ht.2.2.ge⟩)
    have hs : (p.restrict (pre d.H) c).finish = (q.restrict c (pre d.r)).start :=
      (hp'' c ⟨hx.1,le_rfl⟩).trans hc.2.2
    constructor
    · exact (congrArg p.site hp.2.1.symm).trans (site_initial hp.1)
    exact (join_right hp'.1 hq'.1 rfl hs (show c ≤ pre d.r from hy.2)).trans
      ((hq'' _ ⟨hy.2,le_rfl⟩).trans (congrArg q.site ht.2.2.symm))
  obtain ⟨he,hf,heq⟩ := ((hg _ _ sp).2.2 p hp).2.2.2.2 q ht |>.2 c hc
  obtain ⟨a,b⟩ := edge p q hp ht hc
  obtain ⟨a',b'⟩ := edge q p ht hp ⟨hc.2.1,hc.1,hc.2.2.symm⟩
  exact ⟨_,_,he,hf,a,a',b,b',heq⟩

lemma optimal_score (U : UprightPaths.{u}) (hq : d.Quiet) {p : History} {side : Bool}
    (h : d.BestPrefix side p) :
    ∃ k, (menu d.list side).site k = p.start ∧
      arr d.m d.r d.H (menu d.list side) (d.site side) =
        ↑((menu d.list side).offer k + pay p) := by
  obtain ⟨hp,hf,v,hv,hm⟩ := h
  rw [ticket_eq] at hv
  have hl := arr_ge U hq.1 (cut_range hq).2.le hp hv
  rw [hf] at hl
  obtain ⟨k,hk,rfl⟩ := ticket_iff.mp hv
  refine ⟨k,hk,le_antisymm ?_ hl⟩
  obtain ⟨w,hw⟩ := WithBot.ne_bot_iff_exists.mp (ne_bot_of_gt ((WithBot.bot_lt_coe _).trans_le hl))
  obtain ⟨q,hq',hfi,hs⟩ := arr_attained U hq.1 (cut_range hq).2.le hw.symm
  rw [← hw,WithBot.coe_le_coe]
  rw [← ticket_eq] at hs
  exact hm.2 ⟨q,hq',hfi,hs⟩

lemma apart (U : UprightPaths.{u}) (hq : d.Quiet) (hb : b ∈ d.data.prices d.o.2)
    {p q : History} (hp : d.BestPrefix true p) (ht : d.BestPrefix false q) :
    p.Apart q none := by
  intro c hc
  obtain ⟨e,f,he,hf,es,fs,ef,ff,heq⟩ := crossed U hq hp.1 ht.1 hc
  obtain ⟨k,hk,hv⟩ := optimal_score U hq hp
  obtain ⟨i,hi,hw⟩ := optimal_score U hq ht
  have h1 := arr_ge U hq.1 (cut_range hq).2.le he
    (ticket_iff.mpr ⟨k,hk.trans es.symm,rfl⟩ : scored (ticket d.list) e (d.list.offer k + pay e))
  have h2 := arr_ge U hq.1 (cut_range hq).2.le hf
    (ticket_iff.mpr ⟨i,hi.trans fs.symm,rfl⟩ : scored (ticket (Exchange.single d.list)) f (0 + pay f))
  rw [ef,ht.2.1] at h1
  rw [ff,hp.2.1,arr_single] at h2
  change arr d.m d.r d.H (Exchange.single d.list) (d.o.2+1) = ↑((0:ℝ)+pay q) at hw
  rw [arr_single] at hw
  have ha : (↑((0+pay f)+b):WithBot ℝ) < ↑(d.list.offer k + pay p) :=
    (add_le_add_left h2 (b:WithBot ℝ)).trans_lt (hb.1.trans_eq hv)
  have hj : (↑(d.list.offer k + pay e):WithBot ℝ) < ↑((0+pay q)+b) :=
    h1.trans_lt (hb.2.1.trans_eq (congrArg (· + (b:WithBot ℝ)) hw))
  rw [WithBot.coe_lt_coe] at ha hj
  linarith only [ha,hj,heq]

end TetrominoDeposition.Sh.Upright.Witness
