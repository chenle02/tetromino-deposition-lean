module

public import TetrominoDeposition.Cell.GlueLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Split the positive half at the cut, reflect its prefix, and put
the old negative half beyond this prefix. -/
def cutParts (a : Time) (x : ClockField) : Axis :=
  (restart (fun _ => a) x, mirror a (through (fun _ => a) x))

def moveParts (a : Time) (x : Axis) : Axis :=
  ((cutParts a x.1).1,glue (fun _ => a) ((cutParts a x.1).2, x.2))

lemma cut_law (h : MarkedClocks α P N B) (a : Time) :
    let Q := P.map (clocksOf N B)
    MeasurePreserving (cutParts a) Q (Q.prod (Q.map (through (fun _ => a)))) := by
  let Q := P.map (clocksOf N B)
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (clocks_meas h).aemeasurable).mpr inferInstance
  exact Measure.measurePreserving_swap.comp
    (((mirror_law h a).prod (MeasurePreserving.id Q)).comp (split_law h (fun _ => a)))

lemma parts_law (h : MarkedClocks α P N B) (a : Time) :
    let Q := P.map (clocksOf N B)
    MeasurePreserving (moveParts a) (Q.prod Q) (Q.prod Q) := by
  let Q := P.map (clocksOf N B)
  have : IsProbabilityMeasure Q := (Measure.isProbabilityMeasure_map_iff (clocks_meas h).aemeasurable).mpr inferInstance
  let R := Q.map (through (fun _ => a))
  exact ((MeasurePreserving.id Q).prod (glue_law h (fun _ => a))).comp
    ((measurePreserving_prodAssoc Q R Q).comp ((cut_law h a).prod (MeasurePreserving.id Q)))

end TetrominoDeposition.Cell
