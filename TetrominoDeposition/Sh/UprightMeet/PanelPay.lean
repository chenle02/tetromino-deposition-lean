/-
Le Chen. T:sh-order, I10i V.2. Payments add over cuts of the ordinary history. Book,
Chapter 20. Adapts Shells.Diameter.SpliceCut and SpliceSum.
-/
module

public import TetrominoDeposition.Sh.UprightMeetingsTarget
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
public import TetrominoDeposition.Shells.Diameter.SpliceCut
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Cell (AxisZ)
open Shells
open Shells.Diameter (splice_restrict)

variable {X : AxisZ} {p : History} {a b c d : Layer}

lemma pay_join (p q : History) : pay (p.join q) = pay p + pay q := by
  simp [pay,Bar.historyReward,History.join,add_div]

lemma pay_split (hp : p.Valid X none) (c : Layer) :
    pay p = pay (p.restrict p.first c) + pay (p.restrict c p.last) := by
  rw [← pay_join,CuttingPlanarity.join_split hp c]

lemma pay_nested (p : History) (hac : a ≤ c) (hdb : d ≤ b) :
    pay ((p.restrict a b).restrict c d) = pay (p.restrict c d) := by
  have he : ((p.restrict a b).restrict c d).steps = (p.restrict c d).steps := by
    simp only [History.restrict,List.filter_filter]
    apply congrArg (fun f : Decision → Bool => p.steps.filter f)
    funext e
    apply Bool.eq_iff_iff.mpr
    simp only [Bool.and_eq_true,decide_eq_true_eq]
    grind
  simp only [pay,Bar.historyReward,he]

lemma cost_split (h : Cutting X) (hp : p.Valid X none)
    (ha : IsLayer none a) (_hb : IsLayer none b) (hc : IsLayer none c)
    (hw : p.Within a c) (hab : a ≤ b) (hbc : b ≤ c) (v : ℝ) :
    cost v (p.restrict a c) = cost v (p.restrict a b) + cost v (p.restrict b c) := by
  have hq := (splice_restrict h hp ha hc hw).1.1
  have he := pay_split hq b
  change pay (p.restrict a c) =
    pay ((p.restrict a c).restrict a b) + pay ((p.restrict a c).restrict b c) at he
  rw [pay_nested p le_rfl hbc,pay_nested p hab le_rfl] at he
  simp only [cost,he]
  dsimp only [History.duration,History.restrict]
  ring

end TetrominoDeposition.Sh.Upright.Trace.Meet
