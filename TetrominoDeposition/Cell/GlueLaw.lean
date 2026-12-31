module

public import TetrominoDeposition.Cell.PrefixSplit
public import TetrominoDeposition.Cell.MirrorSamples

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma glue_law (h : MarkedClocks α P N B) (b : Tag → Time) :
    let Q := P.map (clocksOf N B)
    MeasurePreserving (glue b) ((Q.map (through b)).prod Q) Q := by
  have m := clocks_meas h
  refine ⟨glue_meas b,?_⟩
  rw [← (split_law h b).map_eq,Measure.map_map (glue_meas b) (split_meas b),
    Measure.map_map ((glue_meas b).comp (split_meas b)) m]
  exact Measure.map_congr ((field_paths h).mono fun ω hx => glue_split hx b)

/-- Reflecting any deterministic prefix preserves its entire law. -/
lemma mirror_law (h : MarkedClocks α P N B) (a : Time) :
    let Q := P.map (clocksOf N B)
    let R := Q.map (through (fun _ => a))
    MeasurePreserving (mirror a) R R := by
  have m := clocks_meas h
  refine ⟨mirror_at a,?_⟩
  rw [Measure.map_map (mirror_at a) (through_meas _),
    show mirror a ∘ through (fun _ => a) = mirror a from funext (mirror_through a),
    Measure.map_map (mirror_at a) m,Measure.map_map (through_meas _) m]
  exact flat_ext ((mirror_at a).comp m) ((through_meas _).comp m) (mirror_samples a h)

end TetrominoDeposition.Cell
