/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.ReachByCuts
public import TetrominoDeposition.Cell.ReflectInputs

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma right_law (h : MarkedClocks α P N B) (hst : s ≤ t) (y : ℤ) :
    HasLaw (fun ω => outward true (N ω) (B ω) s t y)
      (poissonMeasure (fraction α * (t-s))) P := by
  have hm : AEMeasurable (fun ω => outward true (N ω) (B ω) s t y) P :=
    (nullMeasurable_of_Ici fun k => (orderEvent_meas h s k (fun j => y+j) t).nullMeasurableSet.congr
      (reaches_right_ae h hst k y).symm).aemeasurable
  have hl : HasLaw (fun ω => stream true (N ω) (B ω) y t - stream true (N ω) (B ω) y s)
      (poissonMeasure (fraction α * (t-s))) P := stream_law h y true hst
  refine ⟨hm,Measure.ext_of_Ici _ _ fun k => ?_⟩
  rw [Measure.map_apply_of_aemeasurable hm measurableSet_Ici,
    measure_congr (reaches_right_ae h hst k y),stair_mass h s t k _ (fun _ => y),
    ← hl.map_eq,Measure.map_apply_of_aemeasurable hl.aemeasurable measurableSet_Ici]
  apply measure_congr
  filter_upwards [regular_ae h.1] with ω hw
  exact stair_constant (X:=clocksOf N B ω) ((decomposition _ hw (B ω)).2 true).1 s t y k

lemma outward_law (h : MarkedClocks α P N B) (hst : s ≤ t) (y : ℤ) (right : Bool) :
    HasLaw (fun ω => outward right (N ω) (B ω) s t y)
      (poissonMeasure (fraction α * (t-s))) P := by
  cases right with
  | true => exact right_law h hst y
  | false =>
    simp_rw [outward_reflect]
    exact right_law (reflect_inputs h) hst (-y)

end TetrominoDeposition.Cell
