/- Le Chen. The two upper tail integrals and the integral of the cube of the standard normal
density. Book, Chapter 12. -/
module

public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Set Filter Real
open scoped Topology

namespace TetrominoDeposition.Later.Crossover.Parts.Gaussian

local notation "φ" => gaussianPDFReal 0 1
local notation "γ" => gaussianReal 0 1

private lemma density (x : ℝ) : φ x = (√(2 * π))⁻¹ * exp (-(1 / 2) * x ^ 2) := by
  simp only [gaussianPDFReal, NNReal.coe_one, sub_zero, mul_one]
  congr 2
  ring

private lemma density_deriv (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  rw [show φ = fun y => (√(2 * π))⁻¹ * exp (-(1 / 2) * y ^ 2) from funext density]
  convert (((hasDerivAt_id' x).pow 2).const_mul (-(1 / 2 : ℝ))).exp.const_mul (√(2 * π))⁻¹
    using 1
  simp only [Pi.pow_apply]
  ring

private lemma density_zero : Tendsto φ atTop (𝓝 0) := by
  have h := (exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2)).tendsto_zero_of_tendsto
    tendsto_exp_neg_atTop_nhds_zero
  rw [show φ = fun y => (√(2 * π))⁻¹ * exp (-(1 / 2) * y ^ 2) from funext density]
  simpa only [mul_zero] using h.const_mul (√(2 * π))⁻¹

private lemma weighted_zero : Tendsto (fun x => x * φ x) atTop (𝓝 0) := by
  have decay := rpow_mul_exp_neg_mul_sq_isLittleO_exp_neg (by norm_num : (0 : ℝ) < 1 / 2) 1
  have h := decay.tendsto_zero_of_tendsto (tendsto_exp_atBot.comp
    (tendsto_id.const_mul_atTop_of_neg (by norm_num : -(1 / 2 : ℝ) < 0)))
  convert h.const_mul (√(2 * π))⁻¹ using 1
  · funext x
    rw [density, Real.rpow_one]
    ring
  · rw [mul_zero]

/-- Integrate the derivative of a primitive vanishing at infinity.
Integrability under the normal law supplies integrability of the derivative. -/
private lemma normal_tail {f F : ℝ → ℝ} (hf : Integrable f γ)
    (hd : ∀ x, HasDerivAt F (f x * φ x) x) (hF : Tendsto F atTop (𝓝 0)) (t : ℝ) :
    (∫ x in Ioi t, f x ∂γ) = -F t := by
  have hi : Integrable (fun x => f x * φ x) := by
    rw [gaussianReal_of_var_ne_zero _ one_ne_zero, integrable_withDensity_iff
      (measurable_gaussianPDF _ _) (ae_of_all _ fun _ => gaussianPDF_lt_top)] at hf
    simpa only [toReal_gaussianPDF] using hf
  rw [← integral_indicator measurableSet_Ioi, integral_gaussianReal_eq_integral_smul one_ne_zero]
  have eq : (fun x => φ x • (Ioi t).indicator f x) =
      (Ioi t).indicator (fun x => f x * φ x) := by
    funext x
    by_cases h : t < x <;> simp [indicator, h, mul_comm]
  rw [eq, integral_indicator measurableSet_Ioi,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi.integrableOn hF, zero_sub]

lemma excess_integrable : Integrable (fun x : ℝ => x ^ 2 - 1) γ := by
  have h : Integrable (fun x : ℝ => x ^ 2) γ := by
    have h₂ := (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_norm_pow (by norm_num)
    simpa only [id_eq, Real.norm_eq_abs, sq_abs] using h₂
  exact h.sub (integrable_const _)

lemma excess_tail (t : ℝ) :
    (∫ x in Ioi t, x ^ 2 - 1 ∂γ) = t * φ t := by
  have hd (x : ℝ) : HasDerivAt (fun y => -(y * φ y)) ((x ^ 2 - 1) * φ x) x := by
    convert ((hasDerivAt_id' x).mul (density_deriv x)).neg using 1
    ring
  simpa only [neg_neg] using normal_tail excess_integrable hd
    (by simpa only [neg_zero] using weighted_zero.neg) t

lemma weighted_tail (hf : Integrable (fun x => x * φ x) γ) (t : ℝ) :
    (∫ x in Ioi t, x * φ x ∂γ) = φ t ^ 2 / 2 := by
  have hd (x : ℝ) : HasDerivAt (fun y => -(φ y ^ 2 / 2)) (x * φ x * φ x) x := by
    convert (((density_deriv x).pow 2).div_const 2).neg using 1
    ring
  simpa only [neg_neg] using normal_tail hf hd
    (by simpa using ((density_zero.pow 2).div_const 2).neg) t

/-- The normal expectation of the squared density is the Lebesgue integral of its cube. -/
lemma three_density_square :
    3 * (∫ x, φ x ^ 2 ∂γ) = √3 / (2 * π) := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have cube : (fun x => φ x • φ x ^ 2) =
      fun x => (√(2 * π))⁻¹ ^ 3 * exp (-(3 / 2) * x ^ 2) := by
    funext x
    have e : exp (-(3 / 2) * x ^ 2) = exp (-(1 / 2) * x ^ 2) ^ 3 := by
      rw [← Real.exp_natCast_mul]
      congr 1
      push_cast
      ring
    rw [smul_eq_mul, density, e]
    ring
  have s : √(π / (3 / 2)) = √(2 * π) / √3 := by
    rw [← Real.sqrt_div (by positivity)]
    congr 1
    ring
  rw [cube, integral_const_mul, integral_gaussian, s]
  calc
    _ = (3 / √3) / (√(2 * π)) ^ 2 := by field_simp
    _ = _ := by rw [Real.div_sqrt, Real.sq_sqrt (by positivity)]

end TetrominoDeposition.Later.Crossover.Parts.Gaussian
