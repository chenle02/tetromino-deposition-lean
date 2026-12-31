/-
Le Chen. I10i V.1. Book, Chapter 20. Adapts Sh.UprightMeet.Window and
Shells.SelectedInputs.Canonical for upright payments.
-/
module

public import TetrominoDeposition.Sh.UprightExposure.Reader

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Trace

open Shells
open Shells.Variables (Scales)
open Cell (AxisZ)
open Diameter (slab)

open PanelShift
open Graphical (Time Counts good)
open Diameter (splice_outer splice_two splice_before_lt_after)
open Anchor (pre post axis)
open Meet (translate_pay translate_clock)

universe u

lemma flat_best (paths : UprightPaths.{u}) {n : Counts} (hn : good n)
    (t : Time) (i : ℤ) :
    BestFrom (path n (pre t) (pre 0)) i (score (3/4) n full i (Cell.initialWindow t) .output 0) := by
  have h := (paths.agreement n hn).2 0 t bot_le i
  simpa only [BestFrom,tilted,zero_mul,add_zero] using! h.2.2 0

lemma close_end (paths : UprightPaths.{u}) {n : Counts} (hn : good n)
    {t : Time} {x : ℤ} {G : ℝ} (h : BestFrom (path n (pre t) (pre 0)) x G) :
    BestFrom (path n (before (-(t:ℝ))) (after 0)) x G := by
  have hcut := CuttingPlanarity.cutting (axis n)
  have hzero : pre 0 = before 0 := by simp [pre]
  rw [hzero] at h
  constructor
  · obtain ⟨p,hp,hi,rfl⟩ := h.1
    have hq := (paths.agreement n hn).1 0 p.finish
    simp only [hzero,post,NNReal.coe_zero,neg_zero,Graphical.ring,lt_self_iff_false,false_and,
      ite_false] at hq
    have hh : (p.finish,0) ∈ outcomes (axis n) none (before 0) (after 0) p.finish := by
      rw [hq]; exact rfl
    obtain ⟨q,hq,he,hf⟩ := hh
    refine ⟨_,(splice_two hcut hp hq he.symm).1,hi,?_⟩
    rw [Meet.pay_join, ← show (0:ℝ) = pay q from congrArg Prod.snd hf,add_zero]
  · rintro _ ⟨p,hp,hi,rfl⟩
    have hu : p.Within (before 0) (before 0) :=
      ⟨hp.2.1.trans_le (Selected.before_mono (neg_nonpos.mpr t.2)),
        le_rfl,(splice_before_lt_after _).le.trans_eq hp.2.2.symm⟩
    obtain ⟨hl,he,_,hr,_⟩ := splice_outer hcut hp (.inl rfl) (.inl rfl) hu
    rw [Meet.pay_split hp.1 (before 0),(splice_quiet (fun z => Selected.zero_quiet _ z) hr).2,add_zero]
    exact h.2 ⟨_,hl,he.trans hi,rfl⟩

lemma matched_best {X : AxisZ} {n : Counts} {a t G : ℝ} {i : ℤ}
    (ha : 0 ≤ a) (hm : Meet.Matches (a+t) X n)
    (h : BestFrom (path n (before (-t)) (after 0)) i G) :
    BestFrom (slab a t X) i G := by
  constructor
  · obtain ⟨p,hp,hi,rfl⟩ := h.1
    have hh : ∀ r, -t ≤ r → r ≤ 0 → ∀ k, Launch (axis n) r k ↔ Launch X (r+(a+t)) k := by
      intro r hr hu k
      have he := hm (r+(a+t)) (by linarith) (by linarith) k
      rw [add_neg_cancel_right] at he
      exact he.symm
    have ht := translate_clock hh hp
    rw [show -t+(a+t) = a by ring,zero_add] at ht
    exact ⟨_,ht,hi,translate_pay _ _⟩
  · rintro _ ⟨p,hp,hi,rfl⟩
    have ht := translate_clock (r := -(a+t)) (a := a) (b := a+t)
      (X := X) (Y := axis n) (fun s hs => hm s (ha.trans hs)) hp
    rw [show a + -(a+t) = -t by ring,add_neg_cancel] at ht
    exact h.2 ⟨_,ht,hi,translate_pay _ _⟩

end TetrominoDeposition.Sh.Upright.Trace
