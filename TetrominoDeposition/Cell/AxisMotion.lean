module

public import TetrominoDeposition.Cell.PartsReader
public import TetrominoDeposition.Cell.Translations

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

lemma spatial_law (h : MarkedClocks α P N B) (d : ℤ) :
    let Q := P.map (clocksOf N B)
    MeasurePreserving (spatial d) Q Q := by
  have mf : Measurable (fun z : Counts × Bits => fieldOf z.1 z.2) :=
    Measurable.of_eval fun p => (stream_measurable p.2).eval
  refine ⟨spatial_meas d,?_⟩
  rw [Measure.map_map (spatial_meas d) (clocks_meas h)]
  exact ((input_law (shifted_inputs h d) h).comp mf).map_eq

lemma axis_law (h : MarkedClocks α P N B) (a : ℝ) (d : ℤ) :
    let Q := P.map (clocksOf N B)
    MeasurePreserving (axisReader a d) (Q.prod Q) (Q.prod Q) := by
  let Q := P.map (clocksOf N B)
  have hd := (spatial_law h d).prod (spatial_law h d)
  by_cases ha : 0 ≤ a
  · have he : axisReader a d = Prod.map (spatial d) (spatial d) ∘ halfReader a.toNNReal := by
      funext x
      simp [axisReader,ha]
    rw [he]
    exact hd.comp (half_law h _)
  have hs : MeasurePreserving Prod.swap (Q.prod Q) (Q.prod Q) := Measure.measurePreserving_swap
  have he : axisReader a d = Prod.map (spatial d) (spatial d) ∘
      Prod.swap ∘ halfReader (-a).toNNReal ∘ Prod.swap := by
    funext x
    simp [axisReader,ha]
  rw [he]
  exact hd.comp (hs.comp ((half_law h _).comp hs))

end TetrominoDeposition.Cell
