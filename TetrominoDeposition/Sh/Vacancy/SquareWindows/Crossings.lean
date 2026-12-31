/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Inserted
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

open CuttingPlanarity
variable {s t : Trial} {V : Windows} {L : ℝ} {a : Bool → ℝ} {h : ℝ}
  {p q : History} {J : Bool} {j x y : ℤ} {e v : ℝ}

lemma Split.cross (hs : s.Valid) (hq : s.Quiet) (hj : Jump j x y e)
    (hv : Split s J x y v) : Cross s j J x y (v + e) := by
  unfold Split at hv
  rw [cut_eq hs] at hv
  obtain ⟨p,q,r,hp,hh,⟨i,hi',rfl⟩,hx,hy,rfl⟩ := hv
  have dl : IsLayer none (lo s) := pre_layer _ _
  have il : lo s ∈ Icc (pre s.T) (hi s) := ⟨start_lo s,lo_hi s⟩
  obtain ⟨hl,hr,hf,ha,hb⟩ := cut_path hp dl il
  have silent := instant_only hs.1.1 hr
  rw [ite_eq_right (hq _)] at silent
  obtain ⟨r,hr',rs,re⟩ := (Vacancy.edge_iff (good_ins hs hq j) _ _ _ _).mp
    ((jump_iff hs hq j x y e).mp hj)
  obtain ⟨rf,rv⟩ := Prod.mk.inj re
  have start : (p.restrict (pre s.T) (lo s)).finish = s.o.2+x :=
    hf.trans (silent.1.symm.trans (hb.trans hx))
  obtain ⟨hu,hu',hl',_⟩ := glue ((before_ins hs hq j _).mpr hl) hr' (start.trans rs.symm)
  obtain ⟨hw,_,hlo,hhi⟩ := glue hu ((after_ins hs hq j _).mpr hh)
    (hu'.trans (rf.symm.trans hy.symm))
  refine ⟨_,hw,⟨i,ha.trans hi',?_⟩,?_,?_⟩
  · rw [pay_split hp (on_path hp dl il),silent.2,pay_join,pay_join,← rv]
    ring
  · rw [hlo _ (lo_hi s),hl' _ le_rfl]
    exact start
  rw [hhi _ le_rfl]
  change q.site (hi s) = _
  rw [← hh.2.1,site_initial hh.1,hy]

def opt (s : Trial) (j : ℤ) (J : Bool) :=
  maximum (inserted s j) s.T (s.cls J)

lemma opt_spec (hs : s.Valid) (hq : s.Quiet) (j : ℤ) (J : Bool) :
    IsGreatest (totals (inserted s j) (s.cls J) (pre s.T) (post 0)) (opt s j J) := by
  obtain ⟨m,hm⟩ := totals_max (good_ins hs hq j) (s.cls J) (full_span s.T)
  rw [opt,maximum,hm.csSup_eq]
  exact hm

lemma Cross.le (hs : s.Valid) (hq : s.Quiet) (hc : Cross s j J x y v) : v ≤ opt s j J := by
  obtain ⟨p,hp,hv,_⟩ := hc
  exact (opt_spec hs hq j J).2 ⟨p,hp,hv⟩

lemma best_le_opt (hs : s.Valid) (hq : s.Quiet) (j : ℤ) (J : Bool) :
    s.best J ≤ opt s j J := by
  obtain ⟨x,hx⟩ := best_split hs J
  have hj : Jump j x x (if x = j then 1 else 0) := by
    unfold Jump
    split <;> simp
  refine le_trans (le_add_of_nonneg_right ?_) ((hx.cross hs hq hj).le hs hq)
  split <;> simp

lemma opt_cross (hs : s.Valid) (hq : s.Quiet) (j : ℤ) (J : Bool) :
    ∃ x y, Cross s j J x y (opt s j J) := by
  obtain ⟨p,hp,hv⟩ := (opt_spec hs hq j J).1
  exact ⟨p.site (lo s) - s.o.2,p.site (hi s) - s.o.2,p,hp,hv,by omega,by omega⟩

lemma Link.liftCross (d : Link s t V L a h) (hL : 1 ≤ L)
    (hs : s.Quiet) (ht : t.Quiet) (hj : j = 0 ∨ j = 1)
    (hc : Cross s j J x y (opt s j J)) :
    ∃ v, Cross t j J x y v ∧ opt s j J + a J + h ≤ v := by
  obtain ⟨e,w,he,hw,eq⟩ := hc.split d.left hs
  obtain ⟨w',hw',le⟩ := d.send (he.step hj) hw (by linarith [best_le_opt d.left hs j J])
  exact ⟨_,hw'.cross d.right ht he,by linarith⟩

lemma Link.opt_le (d : Link s t V L a h) (hL : 1 ≤ L)
    (hs : s.Quiet) (ht : t.Quiet) (hj : j = 0 ∨ j = 1) (J : Bool) :
    opt s j J + a J + h ≤ opt t j J := by
  obtain ⟨x,y,hc⟩ := opt_cross d.left hs j J
  obtain ⟨v,hv,le⟩ := d.liftCross hL hs ht hj hc
  exact le.trans (hv.le d.right ht)

lemma Link.cross (d : Link s t V L a h) (hL : 1 ≤ L)
    (hs : s.Quiet) (ht : t.Quiet) (hj : j = 0 ∨ j = 1)
    (hc : Cross s j J x y (opt s j J)) :
    Cross t j J x y (opt t j J) := by
  obtain ⟨v,hv,le⟩ := d.liftCross hL hs ht hj hc
  have opp := d.symm.opt_le hL ht hs hj J
  rw [Pi.neg_apply] at opp
  have eq : v = opt t j J := le_antisymm (hv.le d.right ht) (by linarith)
  exact eq ▸ hv

end TetrominoDeposition.Sh.Vacancy.SquareWindows
