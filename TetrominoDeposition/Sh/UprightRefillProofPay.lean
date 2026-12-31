/-
Le Chen. T:sh-order, I13 R4. L:sh-i13. Add the normalized pay on three adjacent pieces.
Adapted from Shells.Diameter.SpliceCut and SpliceJoin. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofSplice
public import TetrominoDeposition.Shells.Diameter.SpliceJoin

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice

open Graphical (Counts good regular ring Clocks Time)
open Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
open Cell (AxisZ)
variable {a b c d : Layer} {X : AxisZ} {p q r : History}
  {u v : Layer}

lemma pay_cut (h : Cutting X) (hp : p.Valid X none) (ha : p.On none a) :
    pay p = pay (p.restrict p.first a) + pay (p.restrict a p.last) := by
  rw [← Box.pay_append,h.2.1 p none hp a ha]

lemma nested_pay (p : History) (hac : a ≤ c) (hdb : d ≤ b) :
    pay ((p.restrict a b).restrict c d) = pay (p.restrict c d) := by
  have he : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps := by
    simp only [History.restrict,List.filter_filter]
    apply congrArg (fun f : Decision → Bool => p.steps.filter f)
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  simp only [pay,Bar.historyReward,he]

lemma pay_three (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (hb : IsLayer none b) (hw : p.Within a b) :
    pay p = pay (p.restrict p.first a) + pay (p.restrict a b) +
      pay (p.restrict b p.last) := by
  obtain ⟨hl,hab,hr⟩ := hw
  have hq := (h.1 p none hp p.first b hp.1 hb ⟨le_rfl,hl.trans hab,hr⟩).1.1
  have he := pay_cut h hq (show (p.restrict p.first b).On none a from ⟨ha,hl,hab⟩)
  change pay (p.restrict p.first b) =
    pay ((p.restrict p.first b).restrict p.first a) +
    pay ((p.restrict p.first b).restrict a b) at he
  rw [nested_pay p le_rfl hab,nested_pay p hl le_rfl] at he
  rw [pay_cut h hp (show p.On none b from ⟨hb,hl.trans hab,hr⟩),he]

lemma join_pay (h : Cutting X)
    (hp : p.Across X none u a) (hq : q.Across X none a b) (hr : r.Across X none b v)
    (hpq : p.finish = q.start) (hqr : q.finish = r.start) :
    ∃ w : History, w.Across X none u v ∧ w.start = p.start ∧ w.finish = r.finish ∧
      pay w = pay p + pay q + pay r := by
  obtain ⟨he,hf⟩ := Diameter.splice_two h hp hq hpq
  obtain ⟨hw,hg⟩ := Diameter.splice_two h he hr (hf.trans hqr)
  exact ⟨_,hw,rfl,hg,by rw [Box.pay_append,Box.pay_append]⟩

end TetrominoDeposition.Sh.Upright.Refill.ExteriorPrice
