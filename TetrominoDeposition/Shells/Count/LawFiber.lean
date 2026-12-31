/-
Le Chen. Pass from a positive fraction of successful draws to an integral. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Shells.Count.Test
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Shells.Count

open Cell (AxisZ)

variable {S : Type*} [MeasurableSpace S] {σ : Measure S} [IsProbabilityMeasure σ]

private lemma law_half {U : Set S} (hu : 1/2 ≤ σ.real U) : 1 ≤ 2 * σ U := by
  have hh := ENNReal.one_le_ofReal.mpr (show 1 ≤ 2 * σ.real U by linarith)
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ofReal_measureReal] at hh
  exact hh

/-- The comparison only has to hold for almost every successful seed. -/
lemma law_fiber {U : Set S} (mu : MeasurableSet U) (hu : 1/2 ≤ σ.real U)
    {x : ℝ≥0∞} {g : S → ℝ≥0∞} (h : ∀ᵐ s ∂σ, s ∈ U → x ≤ g s) :
    x ≤ 2 * ∫⁻ s, g s ∂σ := by
  calc
    x = 1 * x := (one_mul _).symm
    _ ≤ (2 * σ U) * x := mul_le_mul_of_nonneg_right (law_half hu) bot_le
    _ = 2 * ∫⁻ _ in U, x ∂σ := by rw [setLIntegral_const, mul_assoc, mul_comm (σ U)]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((setLIntegral_mono_ae' mu h).trans (setLIntegral_le_lintegral _ _)) bot_le

end TetrominoDeposition.Shells.Count
