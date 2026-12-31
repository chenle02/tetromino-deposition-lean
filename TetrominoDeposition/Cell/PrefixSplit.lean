module

public import TetrominoDeposition.Cell.AxisTarget
public import TetrominoDeposition.Cell.FreshClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- A prefix and an independent fresh continuation, for each tag. -/
def splitField (b : Tag → Time) (x : ClockField) : Axis := (through b x,restart b x)

def glue (b : Tag → Time) (z : Axis) : ClockField :=
  fun p t => z.1 p (min t (b p)) + z.2 p (t - b p)

lemma split_meas (b : Tag → Time) : Measurable (splitField b) :=
  (through_meas b).prodMk (restart_meas b)

lemma glue_meas (b : Tag → Time) : Measurable (glue b) := by unfold glue; fun_prop

lemma glue_split {x : ClockField} (hx : ∀ p, x p 0 = 0 ∧ Monotone (x p))
    (b : Tag → Time) : glue b (splitField b x) = x := by
  funext p t
  rcases le_total t (b p) with h|h
  · simp [glue,splitField,through,restart,min_eq_left h,tsub_eq_zero_of_le h]
  · simp [glue,splitField,through,restart,min_eq_right h,add_tsub_cancel_of_le h,
      Nat.add_sub_of_le ((hx p).2 h)]

lemma split_law (h : MarkedClocks α P N B) (b : Tag → Time) :
    let Q := P.map (clocksOf N B)
    MeasurePreserving (splitField b) Q ((Q.map (through b)).prod Q) := by
  have m := clocks_meas h
  refine ⟨split_meas b,?_⟩
  rw [Measure.map_map (split_meas b) m,Measure.map_map (through_meas b) m]
  exact ((restart_independent h b).map_prod_eq_prod_map_map
    ((through_meas b).comp m).aemeasurable ((restart_meas b).comp m).aemeasurable).trans
      (congrArg (Measure.prod _) (restart_law h b).map_eq)

end TetrominoDeposition.Cell
