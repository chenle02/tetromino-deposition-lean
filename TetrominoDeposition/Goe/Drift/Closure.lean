/-
Le Chen. T:goe-flat: the two targets of `DriftTarget.lean`, and with them the step
properties `StepSupply`. Book, Chapter 18.
-/
module

public import TetrominoDeposition.Goe.StepSupplyTarget
public import TetrominoDeposition.Goe.DriftTarget
import TetrominoDeposition.Goe.Drift.StepTail
import TetrominoDeposition.Goe.Drift.Current
import TetrominoDeposition.Goe.Supply.StepSupplyClosure
import TetrominoDeposition.Goe.Line.Exists
import TetrominoDeposition.Goe.Line.Growth
import TetrominoDeposition.Goe.Line.Drift

@[expose] public section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Goe

/-- **U6, first part**: the bound on one step, and the continuity of its output. -/
theorem stepTail_holds : StepTailTarget := Drift.stepTail_target Line.lineGrowth

/-- **U6, second part**: drifts are preserved, and the mean current is linear in time. -/
theorem drift_holds : DriftTarget := fun Ω _ P _ K V hV e => by
  obtain ⟨t, oc⟩ := stepTail_holds Ω P (stepsOf K) V (fun h _ => Supply.steps_meas e h)
    (fun _ hh ω => Supply.steps_cont e hh ω) e.strip
  have kept := Drift.drift_kept e t oc Line.lineDrift hV
  exact ⟨kept, Drift.current_linear Line.lineExistence e t oc kept⟩

/-- **The step properties used by the joining**, without hypotheses. -/
theorem stepSupply_holds : StepSupply := Supply.stepSupply_of_tail stepTail_holds

end TetrominoDeposition.Goe
