/-
Le Chen. Sum the changed tests in one field. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.SumBound
public import TetrominoDeposition.Shells.Count.SumIndicators

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

variable {Ω : Type*} [MeasurableSpace Ω] {I : Type} [Fintype I]

/-- Use the simultaneous multiplicity on the output field, keeping
the same exterior event inside every integral. -/
lemma sum_output {ρ : Measure Ω} {H : Set Ω} (hH : MeasurableSet H)
    (F : I → Set Ω) (hf : ∀ i, MeasurableSet (F i))
    {M p : ℕ} {K : ℝ≥0∞} {g : Ω → ℝ≥0∞} (hg : Measurable g)
    (hm : ∀ᵐ w ∂ρ, (∑ i, (F i).indicator (fun _ => (1:ℝ≥0∞)) w) ≤ M)
    (h : (∫⁻ w in H, g w ^ p ∂ρ) ≤ K * ρ H) :
    (∑ i, ∫⁻ w, (H ∩ F i).indicator (fun w => (g w + M)^p) w ∂ρ) ≤
      M * (2^p * (K + (M:ℝ≥0∞)^p)) * ρ H := by
  have hi : Measurable (fun w => (g w + M)^p) :=
    (hg.add measurable_const).pow_const p
  rw [sum_indicators ρ hH F hf hi]
  calc
    _ ≤ ∫⁻ w in H, M * (g w + M)^p ∂ρ := by
      apply setLIntegral_mono_ae' hH
      exact hm.mono fun _ hw _ => mul_le_mul_of_nonneg_right hw bot_le
    _ ≤ _ := by
      rw [lintegral_const_mul _ hi, mul_assoc]
      exact mul_le_mul_of_nonneg_left (shifted_moment hg h M) bot_le

end TetrominoDeposition.Shells.Count
