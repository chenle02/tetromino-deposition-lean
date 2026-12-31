/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.TrialEquality
public import TetrominoDeposition.Cell.FreshClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

def orderEvent (N : Ω → Counts) (B : Ω → Bits) (s : Time) (k : ℕ) (f : ℕ → ℤ) (r : Time) :=
  {ω | stair (clocksOf N B ω) s k f r}

def stickyLater (N : Ω → Counts) (B : Ω → Bits) (z : ℤ) (r t : Time) :=
  {ω | clocksOf N B ω (z,true) r < clocksOf N B ω (z,true) t}

omit [IsProbabilityMeasure P] in
lemma orderEvent_meas (h : MarkedClocks α P N B) (s : Time) (k : ℕ) (f : ℕ → ℤ) (r : Time) :
    MeasurableSet (orderEvent N B s k f r) :=
  (stair_meas _ _ _ _).preimage (clocks_meas h)

omit [IsProbabilityMeasure P] in
lemma stickyLater_meas (h : MarkedClocks α P N B) (z : ℤ) (r t : Time) :
    MeasurableSet (stickyLater N B z r t) :=
  measurableSet_lt (clocks_meas h).eval.eval (clocks_meas h).eval.eval

lemma stair_order (h : MarkedClocks α P N B) (s t : Time) (k : ℕ) (f : ℕ → ℤ) (z : ℤ) :
    cutOrder P (fun q : TrialCut s t => orderEvent N B s k f (trialTime q))
      (fun q => stickyLater N B z (trialTime q) t) := by
  filter_upwards [field_paths h] with ω hw
  constructor
  · intro i j hij
    exact stair_mono (x:=clocksOf N B ω) (fun _ => (hw _).2) s k f (trialTime_mono hij)
  · intro i j hij hh
    exact lt_of_le_of_lt ((hw (z,true)).2 (trialTime_mono hij)) hh

end TetrominoDeposition.Cell
