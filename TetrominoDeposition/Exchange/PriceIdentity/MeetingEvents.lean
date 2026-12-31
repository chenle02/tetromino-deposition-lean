/-
Le Chen. Pointwise and inner-lintegral form of s.meeting on good clocks as the
sum of two insertion-event probabilities.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentity.MeetingLintegral

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

section ME

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} {B : Ω → Bits} {α : ℝ} {W : ℕ → ℝ} {ζ g : ℝ} {good : Set Ω}

lemma sample_meeting_val (n : ℕ) (l : Ordered.Offers) (o : Cut) (ω : Ω) :
    ((priceFamily N B α W ζ g good).sample n l).meeting o ω =
      if ω ∈ good then
        (if PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o o.2 then (1:ℝ) else 0) +
          (if PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o (o.2 + 1) then (1:ℝ) else 0)
      else 0 := rfl

omit [IsProbabilityMeasure P] in
lemma meeting_inner_lintegral (n : ℕ) (l : Ordered.Offers) (o : Cut)
    (hE0 : MeasurableSet {ω | ω ∈ good ∧
      PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o o.2})
    (hE1 : MeasurableSet {ω | ω ∈ good ∧
      PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o (o.2 + 1)}) :
    (∫⁻ ω, ENNReal.ofReal (((priceFamily N B α W ζ g good).sample n l).meeting o ω) ∂P) =
      P {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o o.2} +
        P {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o (o.2 + 1)} := by
  let E0 : Set Ω := {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o o.2}
  let E1 : Set Ω := {ω | ω ∈ good ∧ PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o (o.2 + 1)}
  have hE0m : MeasurableSet E0 := hE0
  have hE1m : MeasurableSet E1 := hE1
  have hof (ω : Ω) : ENNReal.ofReal (((priceFamily N B α W ζ g good).sample n l).meeting o ω) =
      E0.indicator (fun _ => (1:ℝ≥0∞)) ω + E1.indicator (fun _ => (1:ℝ≥0∞)) ω := by
    by_cases hw : ω ∈ good <;>
      by_cases h0 : PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o o.2 <;>
      by_cases h1 : PriceSample.insEvent (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) ((n : ℝ) ^ (1 + ζ)) l o (o.2 + 1) <;>
      simp [E0, E1, sample_meeting_val, hw, h0, h1]
    norm_num
  have hf0 : Measurable (E0.indicator (fun _ => (1:ℝ≥0∞))) := Measurable.indicator measurable_const hE0m
  have hf1 : Measurable (E1.indicator (fun _ => (1:ℝ≥0∞))) := Measurable.indicator measurable_const hE1m
  have hfun : (fun ω => ENNReal.ofReal (((priceFamily N B α W ζ g good).sample n l).meeting o ω)) =
      (fun ω => E0.indicator (fun _ => (1:ℝ≥0∞)) ω + E1.indicator (fun _ => (1:ℝ≥0∞)) ω) := funext hof
  rw [hfun, lintegral_add_left hf0]
  have hi0 : (∫⁻ ω, E0.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P) = P E0 := by
    rw [lintegral_indicator hE0m]
    simp
  have hi1 : (∫⁻ ω, E1.indicator (fun _ => (1:ℝ≥0∞)) ω ∂P) = P E1 := by
    rw [lintegral_indicator hE1m]
    simp
  rw [hi0, hi1]

end ME

end TetrominoDeposition.Exchange.PriceIdentity
