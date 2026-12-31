/- Le Chen. X4, B5. Square windows, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Vacancy.SquareWindows.Carry
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false
open Set MeasureTheory
open scoped Classical

namespace TetrominoDeposition.Sh.Vacancy.SquareWindows
open Graphical Shells Anchor

open CuttingPlanarity
variable {s t : Trial} {V : Windows} {L : ℝ} {J : Bool} {p q : History} {r : ℝ}

abbrev cut (s : Trial) := face s.T s.o.1.toNNReal

lemma lo_zero (h : V.Fits s) : V.lo ≤ after 0 :=
  Prod.Lex.toLex_le_toLex.mpr (.inl h.2.2.1)

lemma zero_hi (h : V.Fits s) : after 0 ≤ V.hi :=
  Prod.Lex.toLex_le_toLex.mpr (.inl h.2.2.2.1)

lemma lo_cut (hs : s.Valid) (h : V.Fits s) :
    s.place V.lo ∈ Icc (pre s.T) (cut s) :=
  ⟨h.2.2.2.2.1,((place_le s).mpr (lo_zero h)).trans_eq (place_cut hs)⟩

lemma hi_cut (hs : s.Valid) (h : V.Fits s) :
    s.place V.hi ∈ Icc (cut s) (post 0) :=
  ⟨(place_cut hs).symm.trans_le ((place_le s).mpr (zero_hi h)),h.2.2.2.2.2⟩

/-- Fixed increments at entry and exit, in the original units of each list. -/
structure Link (s t : Trial) (V : Windows) (L : ℝ) (a : Bool → ℝ) (h : ℝ) : Prop where
  left : s.Valid
  right : t.Valid
  fs : V.Fits s
  ft : V.Fits t
  catchS : V.Catches s L
  catchT : V.Catches t L
  clocks : ∀ u i, V.lo ≤ Shells.before u → after u ≤ V.hi → (u,i) ∈ V.region →
    (s.launchAt u i ↔ t.launchAt u i)
  entry : ∀ J i, i ∈ V.first → t.entry V.lo J i = s.entry V.lo J i + ↑(a J)
  exit : ∀ i, i ∈ V.second → t.exit V.hi i = s.exit V.hi i + ↑h

variable {a : Bool → ℝ} {h : ℝ} (d : Link s t V L a h)

private lemma undo {x y : WithBot ℝ} {v : ℝ} (e : y = x + ↑v) :
    x = y + ↑(-v) := by
  rw [e,add_assoc,← WithBot.coe_add,add_neg_cancel,WithBot.coe_zero,add_zero]

include d

lemma Link.symm : Link t s V L (-a) (-h) :=
  ⟨d.right,d.left,d.ft,d.fs,d.catchT,d.catchS,fun u i hu hv hi => (d.clocks u i hu hv hi).symm,
    fun j i hi => undo (d.entry j i hi),fun i hi => undo (d.exit i hi)⟩

lemma Link.agree : V.Agree s t :=
  ⟨d.clocks,fun J => ⟨a J,d.entry J⟩,h,d.exit⟩

lemma Link.prefix (hp : path s.n (pre s.T) (cut s) p) (hv : fromList (s.cls J) p r)
    (hx : p.site (s.place V.lo) - s.o.2 ∈ V.first)
    (hr : ∀ c, IsLayer none c → V.lo ≤ c → c ≤ after 0 →
      (time c,p.site (s.place c) - s.o.2) ∈ V.region) :
    ∃ p' r', path t.n (pre t.T) (cut t) p' ∧ fromList (t.cls J) p' r' ∧
      p'.finish = p.finish - dz s t ∧ r + a J ≤ r' := by
  obtain ⟨k,hk,rfl⟩ := hv
  let u := p.restrict (pre s.T) (s.place V.lo)
  let w := p.restrict (s.place V.lo) (cut s)
  have il := lo_cut d.left d.fs
  have fl := place_layer s d.fs.1
  obtain ⟨hu,hw,hfu,hsu,hfw⟩ := cut_path hp fl il
  have he := d.entry J _ hx
  simp only [Trial.entry] at he
  rw [show s.o.2 + (p.site (s.place V.lo) - s.o.2) = p.site (s.place V.lo) by omega] at he
  have low := arrival_le (arrival_best d.left.1 (s.cls J) _ _ _)
    ⟨u,hu,⟨k,hsu.trans hk,rfl⟩,hfu⟩
  have le := (add_le_add_left low (↑(a J) : WithBot ℝ)).trans_eq he.symm
  obtain ⟨v,l,el,hl,⟨j,hj,ev⟩,ef⟩ :=
    attained d.right.1 (t.cls J) (fun eq => by
      rw [eq,← WithBot.coe_add] at le
      exact WithBot.coe_ne_bot (le_bot_iff.mp le))
  rw [el,← WithBot.coe_add,WithBot.coe_le_coe] at le
  have hw' : path t.n (t.place V.lo) (cut t) (move s t w) := by
    rw [← show t.place (after 0) = cut t from place_cut d.right]
    apply move_path d.left d.right d.agree d.fs.1 (.inr (.inl rfl)) le_rfl (zero_hi d.fs)
      (((place_le s).mpr (zero_hi d.fs)).trans d.fs.2.2.2.2.2)
      (((place_le t).mpr (zero_hi d.ft)).trans d.ft.2.2.2.2.2)
    · rw [place_cut d.left]; exact hw
    intro c hc hlo hhi
    rw [show w.site (s.place c) = p.site (s.place c) from site_piece hp.1.2.2.2.1
      ⟨(place_le s).mpr hlo,((place_le s).mpr hhi).trans_eq (place_cut d.left)⟩]
    exact hr c hc hlo hhi
  have join : l.finish = (move s t w).start := by
    change l.finish = p.site (s.place V.lo) - (s.o.2 - t.o.2)
    omega
  obtain ⟨hlw,ef',_⟩ := glue hl hw' join
  refine ⟨_,_,hlw,⟨j,hj,rfl⟩,ef'.trans ((move_finish s t w).trans
    (congrArg (· - dz s t) hfw)),?_⟩
  have e : pay p = pay u + pay w := pay_split hp (on_path hp fl il)
  rw [pay_join,move_pay,e]
  linarith

lemma Link.suffix (hq : path s.n (cut s) (post 0) q)
    (hx : q.site (s.place V.hi) - s.o.2 ∈ V.second)
    (hr : ∀ c, IsLayer none c → after 0 ≤ c → c ≤ V.hi →
      (time c,q.site (s.place c) - s.o.2) ∈ V.region) :
    ∃ q', path t.n (cut t) (post 0) q' ∧ q'.start = q.start - dz s t ∧ pay q + h ≤ pay q' := by
  let w := q.restrict (cut s) (s.place V.hi)
  let u := q.restrict (s.place V.hi) (post 0)
  have il := hi_cut d.left d.fs
  have fl := place_layer s d.fs.2.1
  obtain ⟨hw,hu,hfw,hsw,_⟩ := cut_path hq fl il
  have he := d.exit _ hx
  simp only [Trial.exit] at he
  rw [show s.o.2 + (q.site (s.place V.hi) - s.o.2) = q.site (s.place V.hi) by omega] at he
  have span (v : Trial) (hv : V.Fits v) : Span (v.place V.hi) (post 0) :=
    ⟨place_layer v hv.2.1,post_layer _ _,hv.2.2.2.2.2,le_rfl⟩
  obtain ⟨x,ex,hx'⟩ := cont_max d.left.1 (span s d.fs) (q.site (s.place V.hi))
  obtain ⟨y,ey,hy⟩ := cont_max d.right.1 (span t d.ft)
    (t.o.2 + (q.site (s.place V.hi) - s.o.2))
  rw [ex,ey,← WithBot.coe_add,WithBot.coe_inj] at he
  have le : pay u ≤ x := hx'.2 ⟨u,hu,rfl,rfl⟩
  obtain ⟨l,hl,hs,ev⟩ := hy.1
  have hw' : path t.n (cut t) (t.place V.hi) (move s t w) := by
    rw [← show t.place (after 0) = cut t from place_cut d.right]
    apply move_path d.left d.right d.agree (.inr (.inl rfl)) d.fs.2.1 (lo_zero d.fs)
      le_rfl d.fs.2.2.2.2.2 d.ft.2.2.2.2.2
    · rw [place_cut d.left]; exact hw
    intro c hc hlo hhi
    rw [show w.site (s.place c) = q.site (s.place c) from site_piece hq.1.2.2.2.1
      ⟨(place_cut d.left).symm.trans_le ((place_le s).mpr hlo),(place_le s).mpr hhi⟩]
    exact hr c hc hlo hhi
  have join : (move s t w).finish = l.start := by
    rw [move_finish,hs,dz,show w.finish = _ from hfw]
    omega
  refine ⟨_,(glue hw' hl join).1,congrArg (· - dz s t) hsw,?_⟩
  have e : pay q = pay w + pay u := pay_split hq (on_path hq fl il)
  rw [pay_join,move_pay,e]
  linarith

end TetrominoDeposition.Sh.Vacancy.SquareWindows
