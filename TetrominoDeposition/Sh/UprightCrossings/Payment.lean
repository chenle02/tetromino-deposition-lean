/-
Le Chen. T:sh-order, I13e–g. Bounds for upright payments and a common trace under
insertion. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightCrossingsTarget
public import TetrominoDeposition.Shells.Variables.Instant
public import TetrominoDeposition.Shells.CuttingPlanarity.Jump

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Function Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Upright.Crossing

open Shells
open Cell (AxisZ Tag)
open Shells.Variables (Scales)
open Shells.Diameter (Region)
open Shells.Lines (Clock Datum Adds Agree Change Coupled Allowed)

open Shells.CuttingPlanarity

lemma cash_bounds {d : Decision} (h : d.Allowed) :
    0 ≤ Bar.actionReward d ∧ Bar.actionReward d ≤ 4 := by
  have hm := (Variables.decision_bound h).1
  have hm' := abs_le.mp hm
  have hv : d.move = -1 ∨ d.move = 0 ∨ d.move = 1 := by omega
  unfold Bar.actionReward
  cases d.tag with
  | none => simp
  | some z =>
    change 0 ≤ Graphical.weight (1,z.2) 0 d.move ∧ Graphical.weight (1,z.2) 0 d.move ≤ 4
    rcases hv with h|h|h <;> rw [h] <;> cases z.2 <;> decide

lemma cash_bound {p : History} {X : AxisZ} (hp : p.Valid X none) :
    Bar.historyReward p ≤ 4 * (p.steps.length:ℤ) := by
  suffices ∀ l : List Decision, (∀ d ∈ l, d.Allowed) →
      (l.map Bar.actionReward).sum ≤ 4 * (l.length:ℤ) from
    this p.steps fun d hd => (hp.2.2.2.2.1 d hd).1
  intro l hl
  induction l with
  | nil => simp
  | cons d l ih =>
    have hh := (cash_bounds (hl d List.mem_cons_self)).2
    have hi := ih fun e he => hl e (List.mem_cons_of_mem _ he)
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
    omega

lemma pay_le_length {p : History} {X : AxisZ} (hp : p.Valid X none) :
    pay p ≤ p.steps.length := by
  unfold pay
  rw [div_le_iff₀ (by norm_num : (0:ℝ) < 4),mul_comm]
  exact_mod_cast cash_bound hp

end TetrominoDeposition.Sh.Upright.Crossing
