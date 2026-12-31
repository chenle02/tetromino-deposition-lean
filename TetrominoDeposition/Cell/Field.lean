module

public import TetrominoDeposition.Cell.FreshTarget
public import TetrominoDeposition.Cell.StreamsClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}

def clocksOf (N : Ω → Counts) (B : Ω → Bits) (ω : Ω) : ClockField :=
  fieldOf (N ω) (B ω)

omit [IsProbabilityMeasure P] in
lemma clocks_meas (h : MarkedClocks α P N B) : Measurable (clocksOf N B) :=
  Measurable.of_eval fun p => channel_meas h p.1 p.2

lemma field_paths (h : MarkedClocks α P N B) :
    ∀ᵐ ω ∂P, ∀ p, clocksOf N B ω p 0 = 0 ∧ Monotone (clocksOf N B ω p) := by
  filter_upwards [regular_ae h.1] with ω hr
  intro p
  have hs := (decomposition _ hr (B ω) |>.2 p.2).1 p.1
  exact ⟨hs.1, hs.2.1⟩

lemma region_meas (A : Tag → Set Time) : Measurable (region A) := by
  apply Measurable.of_eval
  rintro ⟨p,s,t⟩
  simp only [region]
  split
  · fun_prop
  · exact measurable_const

lemma through_meas (a : Tag → Time) : Measurable (through a) := by
  unfold through
  fun_prop

lemma restart_meas (a : Tag → Time) : Measurable (restart a) := by
  unfold restart
  fun_prop

end TetrominoDeposition.Cell
