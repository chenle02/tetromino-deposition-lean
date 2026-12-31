module

public import TetrominoDeposition.Cell.ObservationTest
public import TetrominoDeposition.Cell.JointBias

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open scoped ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

/-- On a bin containing no observations in its interior it is enough
to weight the bin count by its size. The event sees the extra point
as a launch at the right endpoint. -/
lemma bin_identity (h : MarkedClocks α P N B) (p : Tag) {D : Set ClockField}
    (hm : MeasurableSet D) {s : Finset Time} (hs : Sees s D)
    {a b : Time} (hab : a ≤ b) (he : ∀ t ∈ s, t ∉ Ioo a b) :
    (∫⁻ ω, (binCount p a b (clocksOf N B ω) : ℝ≥0∞) * test D (clocksOf N B ω) ∂P) =
      ↑(intensity α p.2 * (b-a)) *
        ∫⁻ ω, test D (insertAt p b (clocksOf N B ω)) ∂P := by
  let Z := binCount p a b ∘ clocksOf N B
  let Y := exterior p a b ∘ clocksOf N B
  let r := intensity α p.2 * (b-a)
  have mz : Measurable Z := (binCount_meas p a b).comp (clocks_meas h)
  have my : Measurable Y := (exterior_meas p a b).comp (clocks_meas h)
  have hz : HasLaw Z (poissonMeasure r) P := stream_law h p.1 p.2 hab
  have htest := (test_meas hm).comp (rebuild_meas p a b)
  refine Eq.trans ?_ ((size_other mz my hz (exterior_indep h p hab) htest).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [field_paths h] with ω hω
    exact congrArg (fun v => (Z ω : ℝ≥0∞) * v) (hs.original he hab hω p).symm
  · apply congrArg (fun v => (r : ℝ≥0∞) * v)
    apply lintegral_congr_ae
    filter_upwards [field_paths h] with ω hω
    exact hs.extra he hab hω p

end TetrominoDeposition.Cell
