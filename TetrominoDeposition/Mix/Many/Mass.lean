/-
Le Chen. Proof of L:mix-many: the integral of a function over a rare
event, from its norm of order two (Cauchy-Schwarz).
-/
module

public import TetrominoDeposition.Mix.NearCutsTarget
import Mathlib.MeasureTheory.Integral.MeanInequalities

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Mix.Many

/-- **The mass over a rare event.** The function need not be measurable. -/
lemma rare_mass {S : Type*} [MeasurableSpace S] (P : Measure S) (Z : S → ℝ≥0∞) {E : Set S}
    (hE : MeasurableSet E) :
    ∫⁻ ω in E, Z ω ∂P ≤ lpSize P 2 Z * P E ^ (1/2 : ℝ) := by
  obtain ⟨g,hg,hgZ,e⟩ := exists_measurable_le_lintegral_eq (μ := P.restrict E) Z
  rw [e]
  refine le_trans ?_ (mul_le_mul_left (ENNReal.rpow_le_rpow (lintegral_mono fun ω =>
    ENNReal.rpow_le_rpow (hgZ ω) zero_le_two) (by norm_num)) _)
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq P Real.HolderConjugate.two_two
    (f := E.indicator 1) (g := g) (measurable_one.indicator hE).aemeasurable hg.aemeasurable
  have e1 : ∫⁻ ω, (E.indicator (1 : S → ℝ≥0∞) * g) ω ∂P = ∫⁻ ω in E, g ω ∂P := by
    rw [← lintegral_indicator hE]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ E <;> simp [hω]
  have e2 : ∫⁻ ω, E.indicator (1 : S → ℝ≥0∞) ω ^ (2:ℝ) ∂P = P E := by
    rw [← lintegral_indicator_one hE]
    refine lintegral_congr fun ω => ?_
    by_cases hω : ω ∈ E <;> simp [hω]
  rw [e1,e2,mul_comm] at key
  exact key

end TetrominoDeposition.Mix.Many
