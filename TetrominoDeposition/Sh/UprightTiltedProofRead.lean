/-
Le Chen. T:sh-order, I10d. P:sh-bar-count III.2. Book, Chapter 20. Read the bar reward on
a script and translate across ordinary panels. Adapted from Shells.Diameter.SeeScore and
Shells.PanelShift.Closure.
-/
module

public import TetrominoDeposition.Sh.UprightTiltedProofPay
public import TetrominoDeposition.Shells.PanelShift.Closure
public import TetrominoDeposition.Shells.Diameter.SeeScore

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.TiltedPanel

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)
open Shells.Tilted

open Diameter
open PanelShift

/-- The two endpoints and the collected payoff can be read before
testing a script for validity. The stamps never enter the payoff. -/
structure Recorded (p : AxisZ → History) : Prop where
  start : Measurable (fun x => (p x).start)
  finish : Measurable (fun x => (p x).finish)
  reward : Measurable (fun x => Upright.pay (p x))

lemma visible_path {c d : Layer} {E : AxisZ → History → Prop}
    (h : ∀ p, Recorded p → Visible id (fun x => E x (p x))) :
    Visible (id : AxisZ → AxisZ) (fun x => ∃ p : History, p.Across (id x) none c d ∧ E x p) := by
  have H : Visible (id : AxisZ → AxisZ)
      (fun x => ∃ i, x ∈ readSet c d i ∧ E x (readHistory c d i x)) := by
    refine Visible.ex fun i => Visible.and (Visible.of_meas (readSet_meas c d i))
      (h _ ⟨read_start c d i,read_finish c d i,?_⟩)
    simp only [Upright.pay,Bar.historyReward,readHistory,List.map_map,comp_def,
      readDecision,Bar.actionReward]
    exact measurable_const
  refine H.congr fun x hx => ⟨?_,?_⟩
  · rintro ⟨i,hi,he⟩
    exact ⟨_,readHistory_valid hx hi,he⟩
  · rintro ⟨p,hp,he⟩
    obtain ⟨i,hi,rfl⟩ := (readHistory_iff hx).mp hp
    exact ⟨i,hi,he⟩

lemma move_panel {X Y : AxisZ} {a b t : ℝ}
    (h : ∀ r ∈ Ico 0 t, ∀ z, Launch X (a+r) z ↔ Launch Y (b+r) z)
    {p : History} (hp : Diameter.panel a t X p) :
    Diameter.panel b t Y (carry (b-a) p) := by
  let r := b-a
  have hr : a+r=b := add_sub_cancel _ _
  have hf : (carry r p).first = before b := by
    change slide r p.first = _
    rw [hp.2.1,slide_before,hr]
  have hl : (carry r p).last = before (b+t) := by
    change slide r p.last = _
    rw [hp.2.2,carry_last,hr]
  refine ⟨?_,hf,hl⟩
  refine ⟨?_,?_,slide_le.mpr hp.1.2.2.1,carry_ordered r hp.1.2.2.2.1,
          carry_correct hr h hp,carry_complete hr h hp⟩
  · rw [hf]; exact .inl rfl
  · rw [hl]; exact .inl rfl

end TetrominoDeposition.Sh.Upright.TiltedPanel
