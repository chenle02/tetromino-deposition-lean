/-
Le Chen. S6 insertion. A measurable translated origin and the raw record at the identity.
Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Insertion.ReadBalance
public import TetrominoDeposition.Cell.AxisMotion

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Shells.Insertion

open Cell (AxisZ Tag)
open Graphical (Time)

open Cell (Axis ClockPaths)

def frame (o : Origin) (x : Axis) : Axis :=
  if o = (0,0) then x else Cell.axisReader o.1 o.2 x

lemma frame_meas : Measurable (uncurry frame) := by
  change Measurable (fun w : Origin × Axis =>
    if w.1 = (0,0) then w.2 else Cell.axisReader w.1.1 w.1.2 w.2)
  exact Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const)
    measurable_snd (Cell.axis_meas.comp
      (measurable_fst.fst.prodMk (measurable_fst.snd.prodMk measurable_snd)))

lemma frame_meas_at (o : Origin) : Measurable (frame o) :=
  frame_meas.comp (measurable_const.prodMk measurable_id)

lemma frame_origin (x : Axis) : frame (0,0) x = x := ite_eq_left rfl

lemma frame_eq (o : Origin) {X : AxisZ} (hx : RegularAxis X) :
    frame o (axis X) = Cell.recenter o.1 o.2 (axis X) := by
  obtain ⟨h₁,h₂⟩ := read_paths hx
  by_cases h : o = (0,0)
  · subst o
    rw [frame_origin]
    apply Prod.ext <;> funext z t
    · simp [Cell.recenter,Cell.moveForward,Cell.restart,(h₁ z).1]
    · simp [Cell.recenter,Cell.moveForward]
  rw [frame,ite_eq_right h]
  exact Cell.axis_eq _ _ _ h₁ h₂

lemma frame_law {α : unitInterval} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {N : Ω → Graphical.Counts} {B : Ω → Cell.Bits}
    (h : MarkedClocks α P N B) (o : Origin) :
    let Q := P.map (Cell.clocksOf N B)
    MeasurePreserving (frame o) (Q.prod Q) (Q.prod Q) := by
  by_cases ho : o = (0,0)
  · subst o
    rw [show frame (0,0) = id from funext frame_origin]
    exact MeasurePreserving.id _
  rw [show frame o = Cell.axisReader o.1 o.2 from funext fun _ => ite_eq_right ho]
  exact Cell.axis_law h _ _

end TetrominoDeposition.Shells.Insertion
