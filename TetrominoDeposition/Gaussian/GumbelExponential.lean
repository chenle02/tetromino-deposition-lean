/-
Le Chen. Unit exponential tails and the transform used for random offers. Book, Chapter 16.
The comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import Mathlib.Probability.Distributions.Exponential

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Gaussian.Gumbel

lemma positive : ∀ᵐ x ∂expMeasure 1, 0 < x := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  rw [ae_iff]
  simp only [not_lt]
  change expMeasure 1 (Iic 0) = 0
  rw [← ofReal_cdf, cdf_expMeasure_eq zero_lt_one]
  simp

lemma tail {x : ℝ} (hx : 0 ≤ x) :
    expMeasure 1 (Ici x) = ENNReal.ofReal (Real.exp (-x)) := by
  have : IsProbabilityMeasure (expMeasure 1) := isProbabilityMeasure_expMeasure zero_lt_one
  have : NullSingletonClass (expMeasure 1) := by
    change NullSingletonClass (volume.withDensity (exponentialPDF 1))
    infer_instance
  rw [← measure_congr Ioi_ae_eq_Ici, ← ofReal_measureReal (measure_ne_top (expMeasure 1) _),
    ← compl_Iic, measureReal_compl measurableSet_Iic, probReal_univ, ← cdf_eq_real,
    cdf_expMeasure_eq zero_lt_one, ite_eq_left hx, one_mul, sub_sub_cancel]

/-- A change of rate evaluates the Laplace transform without a limiting argument. -/
lemma laplace {a : ℝ} (ha : 0 ≤ a) :
    (∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x))) ∂expMeasure 1) =
      ENNReal.ofReal ((1 + a)⁻¹) := by
  have h : 0 < 1 + a := add_pos_of_pos_of_nonneg one_pos ha
  have m (r : ℝ) : Measurable (exponentialPDF r) :=
    (measurable_exponentialPDFReal r).ennreal_ofReal
  have e (x : ℝ) : exponentialPDF 1 x * ENNReal.ofReal (Real.exp (-(a * x))) =
      ENNReal.ofReal ((1 + a)⁻¹) * exponentialPDF (1 + a) x := by
    rcases le_or_gt 0 x with hx | hx
    · rw [exponentialPDF_of_nonneg hx, exponentialPDF_of_nonneg hx, one_mul, one_mul,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (inv_pos.mpr h).le,
        inv_mul_cancel_left₀ h.ne', ← Real.exp_add]
      congr 2
      ring
    · rw [exponentialPDF_of_neg hx, exponentialPDF_of_neg hx, zero_mul, mul_zero]
  change (∫⁻ x, ENNReal.ofReal (Real.exp (-(a * x)))
    ∂volume.withDensity (exponentialPDF 1)) = _
  have mg : Measurable (fun x => ENNReal.ofReal (Real.exp (-(a * x)))) := by fun_prop
  rw [lintegral_withDensity_eq_lintegral_mul _ (m 1) mg]
  simp only [Pi.mul_apply, e]
  rw [lintegral_const_mul _ (m (1 + a)), lintegral_exponentialPDF_eq_one h, mul_one]

end TetrominoDeposition.Gaussian.Gumbel
