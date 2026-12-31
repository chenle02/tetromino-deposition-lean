/-
Clock exchanges in the book follow the all-sticky draft directed by James Stephens, Section
28, and the planar FPP-fluctuations argument.
-/
module

public import TetrominoDeposition.Cell.SwapAlgebra
public import TetrominoDeposition.Cell.CrossPairs
public import TetrominoDeposition.Cell.GlueLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def halfSwap (b : Horizon) (x : RecordZ × RecordZ) :=
  (splice b x.1 x.2,splice b x.2 x.1)

def rawSwap (b : Horizon) (x : ClockField × ClockField) :=
  Prod.map (glue b) (glue b) (crossPairs (Prod.map (splitField b) (splitField b) x))

lemma raw_law (h : MarkedClocks α P N B) (b : Horizon) :
    let Q := P.map (clocksOf N B)
    MeasurePreserving (rawSwap b) (Q.prod Q) (Q.prod Q) := by
  let Q := P.map (clocksOf N B)
  have : IsProbabilityMeasure Q :=
    (Measure.isProbabilityMeasure_map_iff (clocks_meas h).aemeasurable).mpr inferInstance
  have : IsProbabilityMeasure (Q.map (through b)) :=
    (Measure.isProbabilityMeasure_map_iff (through_meas b).aemeasurable).mpr inferInstance
  have s := split_law h b
  have g := glue_law h b
  exact (g.prod g).comp ((cross_law _ _).comp (s.prod s))

lemma store_meas : Measurable storeField := by unfold storeField; fun_prop

lemma halfSwap_meas (b : Horizon) : Measurable (halfSwap b) := by
  unfold halfSwap splice
  fun_prop

end TetrominoDeposition.Cell
