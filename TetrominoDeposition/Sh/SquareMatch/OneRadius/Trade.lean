/- Le Chen. Trading two interior pieces at a meeting on the entry or exit side. -/
module

public import TetrominoDeposition.Sh.SquareMatch.OneRadius.Optimal

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Filter Function Set
open scoped Classical ENNReal

namespace TetrominoDeposition.Sh.SquareMatch.Join

open Shells Exchange Anchor
open Shells.Lines (Datum Allowed)
open Exchange.Match (stripStart stripSpan stripLines owner assigned seen hole)
open Cell (Tag fillAt)
open Shells.Variables (Scales Readers radius side assign)
open Cell (AxisZ Copies)
open Cuts (Data)

universe u

open Refill (cost)
open Shells.CuttingPlanarity
open Shells.Variables (on_first on_last nearTime nearSite time_mono before_layer after_layer
  before_after earlier cut_cut)
variable {s t : Board} {J : Bool} {p q : History} {i j k : ℤ}
  {d u : Layer} {l m x y : ℝ}

lemma front_sum {X : AxisZ} (hp : p.Valid X none)
    (hu : p.On none u) (hd : p.On none d) (h : u ≤ d) :
    front p u + pay (p.restrict u d) = front p d := by
  have h₁ := on_first hp
  have he := pay_section (section_of hp h₁ hd hd.2.1).1 u
  rw [cut_cut (cutting X) hp h₁ hd le_rfl hu.2.1 h,
    cut_cut (cutting X) hp h₁ hd hu.2.1 h le_rfl] at he
  exact he

lemma back_sum {X : AxisZ} (hp : p.Valid X none)
    (hd : p.On none d) (hu : p.On none u) (h : d ≤ u) :
    pay (p.restrict d u) + back p u = back p d := by
  have h₁ := on_last hp
  have he := pay_section (section_of hp hd h₁ hd.2.2).1 u
  rw [cut_cut (cutting X) hp hd h₁ le_rfl h hu.2.2,
    cut_cut (cutting X) hp hd h₁ h hu.2.2 le_rfl] at he
  exact he

namespace Exact

variable (e : Exact s J d i m p l)
include e

lemma send_left (H : Around s.base s.axis) (hu : p.On none u)
    (hq : Endpoints s.axis none u d (p.site u) j q) :
    (↑(l + front p u + pay q) : WithBot ℝ) ≤ s.base.entry d J j := by
  have hp := e.run.1
  have h₁ := section_of hp.1 (on_first hp.1) hu hu.2.1
  have h₂ := h₁.2.2.trans hq.2.1.symm
  have hl := stitch h₁.1 hq.1 h₂
  have hh := front_bound H ⟨hl.1,hl.2.1.trans hp.2.1,hl.2.2⟩
    (show s.offered J (p.restrict p.first u).start l from
      (h₁.2.1.trans (site_initial hp.1)).symm ▸ e.run.2)
    (e.active.2.2.trans_eq hp.2.2)
  rw [finish_stitch h₁.1 hq.1 h₂,hq.2.2,pay_join,← add_assoc] at hh
  exact hh

lemma send_right (H : Around s.base s.axis) (hu : p.On none u)
    (hq : Endpoints s.axis none d u j (p.site u) q) :
    (↑(pay q + back p u) : WithBot ℝ) ≤ s.base.exit d j := by
  have hp := e.run.1
  have h₁ := section_of hp.1 hu (on_last hp.1) hu.2.2
  have hl := stitch hq.1 h₁.1 (hq.2.2.trans h₁.2.1.symm)
  have hh := back_bound H ⟨hl.1,hl.2.1,hl.2.2.trans hp.2.2⟩
  rw [pay_join] at hh
  rw [← hq.2.1]
  exact hh

end Exact

lemma trade_left (hs : Around s.base s.axis) (ht : Around t.base t.axis)
    (ep : Exact s J d i m p l) (eq : Exact t J d j x q y)
    (he : p.MeetsAt q none u) (hu : u ≤ d)
    (hp : Match.SeesSame s.axis t.axis p u d) (hq : Match.SeesSame t.axis s.axis q u d) :
    s.base.entry d J i + t.base.entry d J j ≤ s.base.entry d J j + t.base.entry d J i := by
  have hl := Match.portion (cutting _) ep.run.1.1 he.1 ep.active hu hp
  have hr := Match.portion (cutting _) eq.run.1.1 he.2.1 eq.active hu hq
  rw [he.2.2,ep.site] at hl
  rw [← he.2.2,eq.site] at hr
  rw [ep.entry,eq.entry]
  refine le_trans ?_ (add_le_add (ep.send_left hs he.1 hr) (eq.send_left ht he.2.1 hl))
  rw [← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe]
  linarith only [front_sum ep.run.1.1 he.1 ep.active hu,front_sum eq.run.1.1 he.2.1 eq.active hu]

lemma trade_right (hs : Around s.base s.axis) (ht : Around t.base t.axis)
    (ep : Exact s J d i m p l) (eq : Exact t J d j x q y)
    (he : p.MeetsAt q none u) (hu : d ≤ u)
    (hp : Match.SeesSame s.axis t.axis p d u) (hq : Match.SeesSame t.axis s.axis q d u) :
    s.base.exit d i + t.base.exit d j ≤ s.base.exit d j + t.base.exit d i := by
  have hl := Match.portion (cutting _) ep.run.1.1 ep.active he.1 hu hp
  have hr := Match.portion (cutting _) eq.run.1.1 eq.active he.2.1 hu hq
  rw [he.2.2,ep.site] at hl
  rw [← he.2.2,eq.site] at hr
  rw [ep.exit,eq.exit]
  refine le_trans ?_ (add_le_add (ep.send_right hs he.1 hr) (eq.send_right ht he.2.1 hl))
  rw [← WithBot.coe_add,← WithBot.coe_add,WithBot.coe_le_coe]
  linarith only [back_sum ep.run.1.1 ep.active he.1 hu,back_sum eq.run.1.1 eq.active he.2.1 hu]

end TetrominoDeposition.Sh.SquareMatch.Join
