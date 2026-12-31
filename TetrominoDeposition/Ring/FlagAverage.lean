/-
Le Chen. Averaging an independent count event against one side of the square. Book, Chapter 6.
-/
module

public import TetrominoDeposition.Ring.Deviations
public import Mathlib.Probability.Independence.Integration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {N : Ω → ℕ} {Y : Ω → ℝ}

lemma flag_mean {D : Set ℕ} (hn : AEMeasurable N P)
    (hp : 1/2 ≤ P.real (N ⁻¹' D)) (hi : IndepFun N Y P) (hy : MemLp Y 2 P) :
    Integrable (fun ω => flag D (N ω) * above (Y ω)) P ∧
    1/2 * (∫ ω, above (Y ω) ∂P) ≤ ∫ ω, flag D (N ω) * above (Y ω) ∂P := by
  have ma : Measurable above := (measurable_id.max measurable_const).pow_const _
  have mf : Measurable (flag D) := measurable_of_countable _
  have m₁ := (mf.comp_aemeasurable hn).aestronglyMeasurable
  have m₂ := (ma.comp_aemeasurable hy.aemeasurable).aestronglyMeasurable
  have m₃ := m₁.mul m₂
  have eq : (∫ ω, flag D (N ω) ∂P) = P.real (N ⁻¹' D) := by
    have h := (to_countable D).measurableSet
    rw [← integral_map hn mf.aestronglyMeasurable,flag,integral_indicator_one h,
      map_measureReal_apply_of_aemeasurable hn h]
  constructor
  · refine hy.integrable_sq.mono' m₃ (Eventually.of_forall fun ω => ?_)
    change ‖flag D (N ω) * above (Y ω)‖ ≤ (Y ω)^2
    have h : 0 ≤ above (Y ω) := sq_nonneg _
    rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (flag_le _ _).1 h)]
    exact (mul_le_of_le_one_left h (flag_le _ _).2).trans (above_le _)
  · exact (mul_le_mul_of_nonneg_right (hp.trans_eq eq.symm)
      (integral_nonneg (fun _ => sq_nonneg _))).trans_eq
        ((hi.comp mf ma).integral_mul_eq_mul_integral m₁ m₂).symm

lemma above_integrable (hy : MemLp Y 2 P) : Integrable (fun ω => above (Y ω)) P := by
  have ma : Measurable above := (measurable_id.max measurable_const).pow_const _
  refine hy.integrable_sq.mono' (ma.comp_aemeasurable hy.aemeasurable).aestronglyMeasurable
    (Eventually.of_forall fun ω => ?_)
  change ‖above (Y ω)‖ ≤ (Y ω)^2
  rw [Real.norm_eq_abs,abs_of_nonneg (show 0 ≤ above (Y ω) from sq_nonneg _)]
  exact above_le _

end TetrominoDeposition.Ring
