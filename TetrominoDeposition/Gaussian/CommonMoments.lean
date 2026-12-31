/-
Le Chen. Absolute moments of a centred normal variable increase with its variance. Book,
Chapter 19, L:mix-maxima: only an upper bound for the variance per step enters the comparison
of maxima.
-/
module

public import TetrominoDeposition.Gaussian.NormalStep

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

lemma gauss_abs_scale (D : ℝ≥0) (p : ℕ) :
    (∫ z, |z|^p ∂gaussianReal 0 D) =
      (Real.sqrt D)^p * ∫ z, |z|^p ∂gaussianReal 0 1 := by
  have hs : NNReal.mk (Real.sqrt D ^ 2) (sq_nonneg _) = D := by
    apply NNReal.eq
    change Real.sqrt D ^ 2 = (D:ℝ)
    rw [Real.sq_sqrt D.coe_nonneg]
  have he : (gaussianReal 0 1).map (fun z => Real.sqrt D * z) = gaussianReal 0 D := by
    rw [gaussianReal_map_const_mul, mul_zero, hs, mul_one]
  have hm : Measurable (fun z : ℝ => Real.sqrt D * z) := measurable_const.mul measurable_id
  have hi := gauss_abs_integrable D p
  rw [← he] at hi ⊢
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, integral_const_mul]

lemma gauss_abs_mono {D E : ℝ≥0} (h : D ≤ E) (p : ℕ) :
    (∫ z, |z|^p ∂gaussianReal 0 D) ≤ ∫ z, |z|^p ∂gaussianReal 0 E := by
  rw [gauss_abs_scale D, gauss_abs_scale E]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (Real.sqrt_nonneg _)
    (Real.sqrt_le_sqrt (NNReal.coe_le_coe.mpr h)) _)
    (integral_nonneg fun _ => pow_nonneg (abs_nonneg _) _)

lemma thirdAbs_mono {D E : ℝ≥0} (h : D ≤ E) : thirdAbs D ≤ thirdAbs E := gauss_abs_mono h 3

end TetrominoDeposition.Gaussian
