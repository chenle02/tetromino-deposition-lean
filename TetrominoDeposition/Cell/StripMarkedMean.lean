/-
Le Chen. Average a conditional bound under the original parent flag. Book, Chapter 14
L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripMarkedReader
public import TetrominoDeposition.Cell.LiftRamp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripMarked

lemma average {Ω : Type} [MeasurableSpace Ω] {ρ : Measure Film} [IsProbabilityMeasure ρ]
    {Λ : Measure Ω} [IsProbabilityMeasure Λ] {X : Film × Ω → Film}
    {w Z : Film → ℝ} {b : ℝ} (hx : MeasurePreserving X (ρ.prod Λ) ρ)
    (hw : Measurable w) (hi : ∀ p, w (X p) = w p.1) (hz : Integrable Z ρ)
    (hb : ∀ᵐ f ∂ρ, (∫ g, Z (X (f,g)) ∂Λ) ≤ b) :
    let F := {f | w f = 1}
    Integrable (F.indicator Z) ρ ∧ (∫ f, F.indicator Z f ∂ρ) ≤ ρ.real F * b := by
  intro F
  have hF : MeasurableSet F := measurableSet_eq_fun hw measurable_const
  have h := hz.indicator hF
  refine ⟨h,?_⟩
  have hp := hx.integrable_comp_of_integrable h
  rw [← (ramp_pull hx h.aemeasurable).integral_eq,integral_prod _ hp]
  have hu : Integrable (F.indicator fun _ => b) ρ := (integrable_const _).indicator hF
  refine le_trans (integral_mono_ae hp.integral_prod_left hu ?_) ?_
  · filter_upwards [hb] with f hf
    by_cases e : w f = 1
    · simpa only [comp_apply,Set.indicator,F,mem_ofPred_eq,hi,e,ite_true] using hf
    · simp [Set.indicator,F,hi,e]
  · rw [integral_indicator hF,setIntegral_const,smul_eq_mul]

end StripMarked

end TetrominoDeposition.Cell
