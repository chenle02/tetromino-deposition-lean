/-
Le Chen. T:sh-order, I10i, P:sh-bar-count V.2 and V.4. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.PanelPay
public import TetrominoDeposition.Sh.UprightMeet.Window
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Graphical Shells Shells.Variables

open CuttingPlanarity (cutting site_initial)
open Diameter (slab)
variable {X : Cell.AxisZ} {p q : History} {x y : ℤ} {a b c : Layer} {G H : ℝ}

/-- Compare two unrestricted scores by changing only the prefix,
including every forced stay in that prefix. -/
lemma switch (v : ℝ) (hp : p.Across X none a b) (hc : p.On none c)
    (hq : q.Across X none a c) (hy : q.start = y) (he : q.finish = p.site c)
    (hh : BestFrom (fun w => w.Across X none a b) y H) :
    pay p - H ≤ cost v q - cost v (p.restrict a c) := by
  have hs := (cutting X).1 p none hp.1 c p.last hc.1 hp.1.2.1
    ⟨hc.2.1,hc.2.2,le_rfl⟩
  have hj := ((cutting X).2.2 q (p.restrict c p.last) none hq.1 hs.1.1 hq.2.2 he).1
  rw [hq.2.1,show (p.restrict c p.last).last = b from hp.2.2] at hj
  have hl := hh.2 ⟨_,hj,hy,rfl⟩
  rw [pay_join] at hl
  have hw := pay_split hp.1 c
  rw [hp.2.1] at hw
  have hd : q.duration = (p.restrict a c).duration := by
    simp only [History.duration,hq.2.1,hq.2.2,History.restrict]
  rw [cost,cost,hd]
  linarith only [hw,hl]

variable {S : Scales} {g : ℝ → ℝ} {T r A : ℝ} {n : Counts}

lemma attained_entry (he : EntryBounds S (g 0) r 1 A n a b x none) :
    ∃ G, BestFrom (path n a b) x G := by
  obtain ⟨q,hq,hm,_⟩ := he.1
  refine ⟨pay q,⟨q,hq.1,hq.2.1,rfl⟩,?_⟩
  rintro _ ⟨p,hp,hx,rfl⟩
  exact hm _ ⟨hp,hx,by simp⟩

def restart (T r : ℝ) := before (-T+r)

lemma restart_inside (hr : 0 < r) (ht : r ≤ T) :
    inside 0 T (before (-T)) (restart T r) ∧
    time (before (-T)) < time (restart T r) ∧ restart T r ≤ after 0 := by
  have hle : restart T r ≤ after 0 :=
    Prod.Lex.toLex_le_toLex.mpr (by
      rcases ht.eq_or_lt with he|he
      · exact .inr ⟨show -T+r = 0 by linarith,show (0 : Fin 3) ≤ 2 by decide⟩
      · exact .inl (show -T+r < 0 by linarith))
  have hlt : before (-T) < restart T r :=
    Prod.Lex.toLex_lt_toLex.mpr (.inl (show -T < -T+r by linarith))
  have htime : time (before (-T)) < time (restart T r) := by change -T < -T+r; linarith
  refine ⟨?_,htime,hle⟩
  simp only [inside,Anchor.Span,Anchor.post,NNReal.coe_zero,neg_zero,zero_add]
  exact ⟨⟨.inl rfl,.inl rfl,hlt.le,hle⟩,le_rfl,Prod.Lex.monotone_fst _ _ hle⟩

lemma gap (hs : S.Physical g) (hr : S.t₀ ≤ r) (ht : r ≤ T)
    (he : EntryBounds S (g 0) r 1 A n (before (-T)) (after 0) x none)
    (hx : |(x:ℝ)| ≤ S.W r) (hy : |(y:ℝ)| ≤ S.W r)
    (hx' : BestFrom (path n (before (-T)) (after 0)) x G)
    (hy' : BestFrom (path n (before (-T)) (after 0)) y H)
    {D : ℝ} (hj : ∀ j : ℤ, |(j:ℝ)-y| ≤ (A+2)*S.W r →
      connect (g 0) n (before (-T)) (restart T r) y j (D - A*S.B r)) :
    G - H ≤ D := by
  obtain ⟨⟨p,hp,hx₀,rfl⟩,hm⟩ := hx'
  have hr' := zero_lt_one.trans_le (hs.t₀_ge.trans hr)
  have hB := hs.pos r hr'
  have hc : Portions S (g 0) r A p := by
    apply he.2 _ ⟨hp,hx₀,by simp⟩
    intro z hz
    exact (hm (show pay z ∈ _ from ⟨z,hz.1,hz.2.1,rfl⟩)).trans
      (le_add_of_nonneg_right (by positivity))
  obtain ⟨hd,_,ht'⟩ := restart_inside hr' ht
  have ha : p.On none (before (-T)) :=
    ⟨.inl rfl,hp.2.1.le,hd.1.2.2.1.trans (ht'.trans_eq hp.2.2.symm)⟩
  have hb : p.On none (restart T r) :=
    ⟨.inl rfl,hp.2.1.trans_le hd.1.2.2.1,ht'.trans_eq hp.2.2.symm⟩
  have htime : time (restart T r) - time (before (-T)) = r := by
    change -T + r - -T = r
    ring
  have hpc := hc _ _ ha hb hd.1.2.2.1 htime.ge
  rw [htime] at hpc
  have hpos := hpc.2 _ _ hb ha ⟨hd.1.2.2.1,le_rfl⟩ ⟨le_rfl,hd.1.2.2.1⟩
  have hinit : p.site (before (-T)) = x := by rw [← hp.2.1,site_initial hp.1,hx₀]
  rw [hinit] at hpos
  have hdist : |(p.site (restart T r):ℝ)-y| ≤ (A+2)*S.W r := by
    rw [abs_le] at hpos hx hy ⊢
    constructor <;> nlinarith only [hpos.1,hpos.2,hx.1,hx.2,hy.1,hy.2]
  obtain ⟨q,hq,hi,heq,hcost⟩ := hj _ hdist
  have hq' := switch (g 0) hp hb hq hi heq hy'
  linarith only [hq',hcost,(abs_le.mp hpc.1).1]

end TetrominoDeposition.Sh.Upright.Trace.Meet
