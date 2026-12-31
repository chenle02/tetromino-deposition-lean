module

public import TetrominoDeposition.Cell.RealPoint

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- Cut off the distinguished time by t. For a regular stream the
permitted points are the first X(min t T) points. -/
lemma distinguished_Iic (h : MarkedClocks α P N B) (p : Tag) (T t : Time)
    {D : Set ClockField} (hm : MeasurableSet D) :
    distinguished P (clocksOf N B) p T (D ×ˢ Iic t) =
      ∫⁻ ω, (binCount p 0 (min t T) (clocksOf N B ω) : ℝ≥0∞) *
        test D (clocksOf N B ω) ∂P := by
  rw [← lintegral_indicator_one (hm.prod measurableSet_Iic),
    distinguished_integral (F := (D ×ˢ Iic t).indicator 1) (clocks_meas h) p T
      (measurable_const.indicator (hm.prod measurableSet_Iic))]
  apply lintegral_congr_ae
  filter_upwards [regular_ae h.1] with ω hr
  have he : regular (fun i => clocksOf N B ω (i,p.2)) :=
    (decomposition _ hr (B ω) |>.2 p.2).1
  have hz : clocksOf N B ω p 0 = 0 := (he p.1).1
  simp only [binCount,hz,Nat.sub_zero]
  exact actual_count he D

end TetrominoDeposition.Cell
