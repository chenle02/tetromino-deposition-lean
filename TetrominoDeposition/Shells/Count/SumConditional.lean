/-
Le Chen. Testing the moment against exterior events. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Count.Test

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

variable {Y : Type*} [MeasurableSpace Y] {I : Type} [Fintype I]

/-- Testing against every exterior event also bounds the conditional
moment for every smaller sigma algebra. -/
lemma moment_of_events {ρ : Measure (AxisZ × Y)} [IsProbabilityMeasure ρ]
    {r W : ℝ} {p : ℕ} {K : ℝ≥0∞} {G : Centre → Set AxisZ}
    {E : Centre → Set (AxisZ × Y)} {z : I → Centre}
    (h : ∀ H : Set (AxisZ × Y), MeasurableSet H → Exterior r W z (fun w => w ∈ H) →
      (∫⁻ w in H, tally G E z w ^ p ∂ρ) ≤ K * ρ H) :
    Moment ρ r W p K G E z := by
  refine ⟨h,fun m hm he => ?_⟩
  let Z := fun w => tally G E z w ^ p
  change condLExp m ρ Z ≤ᵐ[ρ] (fun _ => K)
  apply ae_le_of_ae_le_trim (hm := hm)
  apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (μ := ρ.trim hm)
    (measurable_condLExp m ρ Z)
  intro H hH _
  rw [setLIntegral_condLExp_trim hm ρ Z hH, setLIntegral_const,
    trim_measurableSet_eq hm hH]
  exact h H (hm H hH) (he H hH)

lemma moment_zero (ρ : Measure (AxisZ × Y)) [IsProbabilityMeasure ρ]
    (r W : ℝ) (G : Centre → Set AxisZ) (E : Centre → Set (AxisZ × Y)) (z : I → Centre) :
    Moment ρ r W 0 1 G E z := by
  apply moment_of_events
  intro H _ _
  simp only [pow_zero, setLIntegral_const, le_refl]

end TetrominoDeposition.Shells.Count
