/-
Le Chen. I10i, P:sh-bar-count V.4. Keep both exterior pieces of a bar history. Book,
Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.RallyChosen
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Shells.Diameter (slab splice_restrict)

open CuttingPlanarity (cutting)
open Selected.Rally (whole interval within nested same_site start_layer end_layer replace_middle)

variable {X : AxisZ} {p q : History} {u a b v : Layer}
  {T : ℝ} {m : ℕ} {site : Fin m → ℤ} {r : Fin m → ℝ}

private lemma pay_three (hp : p.Across X none u v) (hb : IsLayer none b)
    (hw : p.Within a b) :
    pay p = pay (p.restrict u a) + pay (p.restrict a b) + pay (p.restrict b v) := by
  have hlo := hp.2.1.symm.trans_le hw.1
  have hhi := hw.2.2.trans_eq hp.2.2
  have hwin := within hp le_rfl (hlo.trans hw.2.1) hhi
  have hq := (splice_restrict (cutting _) hp.1 (start_layer hp) hb hwin).1.1
  have ep := pay_split hp.1 b
  rw [hp.2.1,hp.2.2] at ep
  have eq := pay_split hq a
  change pay (p.restrict u b) =
    pay ((p.restrict u b).restrict u a) + pay ((p.restrict u b).restrict a b) at eq
  rw [pay_nested p (le_refl u) hw.2.1,pay_nested p hlo (le_refl b)] at eq
  rw [ep,eq]

/-- Keep the geometric statement of Rally.replace_middle. Recover the
payment from the three marked restrictions, so every stay is retained. -/
private lemma replace_pay (hp : p.Across X none u v) (hw : p.Within a b)
    (hq : q.Across X none a b) (hi : q.start = p.site a) (hj : q.finish = p.site b) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = p.finish ∧
      pay w = pay p - pay (p.restrict a b) + pay q ∧
      w.restrict u a = p.restrict u a ∧ w.restrict a b = q ∧
      w.restrict b v = p.restrict b v := by
  obtain ⟨w,hw',hs,hf,_,hl,hm,hr⟩ := replace_middle (cutting _) hp hw hq hi hj
  refine ⟨w,hw',hs,hf,?_,hl,hm,hr⟩
  have hwin := within hw' (hp.2.1.symm.trans_le hw.1) hw.2.1 (hw.2.2.trans_eq hp.2.2)
  have e := pay_three hw' (end_layer hq) hwin
  rw [hl,hm,hr] at e
  linarith only [e,pay_three hp (end_layer hq) hw]

/-- Apply the reverse replacement to the winner to compare payments.
The exterior equalities are equalities of marked histories. -/
lemma route (hp : slab 0 T X p) (hq : Chosen T site r true X q)
    (ha : p.MeetsAt q none a) (hb : p.MeetsAt q none b)
    (hl : before (0.40*T) ≤ a) (hc : centre T ∈ Icc a b)
    (hr : b ≤ after (0.49*T)) (hu : after (0.49*T) ≤ after T) :
    Reroute T X p (q.site (centre T)) := by
  have h := cutting X
  have hp' := whole.mp hp
  have hq' := whole.mp hq.1.1
  have hlo := (interval hp' ha.1).1
  have hhi := (interval hp' hb.1).2
  have hab := hc.1.trans hc.2
  have hwp := within hp' hlo hab hhi
  have hwq := within hq' hlo hab hhi
  obtain ⟨ha',_,e₁⟩ := ha
  obtain ⟨hb',_,e₂⟩ := hb
  obtain ⟨h₁,h₂,h₃⟩ := splice_restrict h hp'.1 ha'.1 hb'.1 hwp
  obtain ⟨h₄,h₅,h₆⟩ := splice_restrict h hq'.1 ha'.1 hb'.1 hwq
  obtain ⟨z,hz,hs,_,he,_⟩ := replace_pay hq' hwq h₁ (h₂.trans e₁) (h₃.trans e₂)
  have hopt := chosen_max hq (whole.mpr hz) hs
  obtain ⟨w,hw,hi,hj,hk,he₁,he₂,he₃⟩ :=
    replace_pay hp' hwp h₄ (h₅.trans e₁.symm) (h₆.trans e₂.symm)
  refine ⟨w,whole.mpr hw,hi.symm,hj.symm,by linarith only [hk,he,hopt],?_,?_,?_⟩
  · exact same_site h hw.1 hq'.1 ha'.1 hb'.1 (within hw hlo hab hhi) hwq he₂ hc
  · have hin : before 0 ∈ Icc (before 0) a := ⟨le_rfl,hlo⟩
    rw [← nested h hw.1 (start_layer hw) ha'.1
      (within hw le_rfl hlo (hab.trans hhi)) hin hl,he₁]
    exact nested h hp'.1 (start_layer hp') ha'.1
      (within hp' le_rfl hlo (hab.trans hhi)) hin hl
  · have hin : after (0.49*T) ∈ Icc b (after T) := ⟨hr,hu⟩
    rw [← nested h hw.1 hb'.1 (end_layer hw)
      (within hw (hlo.trans hab) hhi le_rfl) hin le_rfl,he₃]
    exact nested h hp'.1 hb'.1 (end_layer hp')
      (within hp' (hlo.trans hab) hhi le_rfl) hin le_rfl

end TetrominoDeposition.Sh.Upright.Trace.Meet
