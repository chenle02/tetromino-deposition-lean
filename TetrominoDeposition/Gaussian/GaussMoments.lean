/-
Le Chen. Gaussian moments for integer distances, including zero. Book, Chapter 16. The
comparison follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Cell.GaussianTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

lemma gauss_abs_integrable (D : ℝ≥0) (p : ℕ) :
    Integrable (fun z : ℝ => |z|^p) (gaussianReal 0 D) := by
  have h : MemLp id p (gaussianReal 0 D) := memLp_id_gaussianReal' p (by simp)
  simpa only [id_eq, Real.norm_eq_abs] using h.integrable_norm_pow'

lemma gauss_scale (d : ℕ) (D : ℝ≥0) :
    (gaussianReal 0 D).map (fun z => Real.sqrt d * z) = gaussianReal 0 (d * D) := by
  have hs : NNReal.mk (Real.sqrt d ^ 2) (sq_nonneg _) = (d : ℝ≥0) := by
    apply NNReal.eq
    change Real.sqrt d ^ 2 = ((d : ℝ≥0) : ℝ)
    rw [NNReal.coe_natCast, Real.sq_sqrt (Nat.cast_nonneg _)]
  rw [gaussianReal_map_const_mul, mul_zero, hs]

/-- Multiplication by √d also handles the point mass at d = 0.
The zeroth moment is one for every d. -/
lemma gauss_abs_moment (d : ℕ) (D : ℝ≥0) (p : ℕ) :
    Integrable (fun z : ℝ => |z|^p) (gaussianReal 0 (d * D)) ∧
    (∫ z, |z|^p ∂gaussianReal 0 (d * D)) =
      (Real.sqrt d)^p * ∫ z, |z|^p ∂gaussianReal 0 D := by
  have hi := gauss_abs_integrable (d * D) p
  refine ⟨hi, ?_⟩
  have hm : Measurable (fun z : ℝ => Real.sqrt d * z) := measurable_const.mul measurable_id
  rw [← gauss_scale d D] at hi ⊢
  rw [integral_map hm.aemeasurable hi.aestronglyMeasurable]
  simp only [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow, integral_const_mul]

lemma gauss_first (d : ℕ) (D : ℝ≥0) :
    Integrable (fun z : ℝ => z) (gaussianReal 0 (d * D)) ∧
    (∫ z, z ∂gaussianReal 0 (d * D)) = 0 := by
  have h : MemLp id 2 (gaussianReal 0 (d * D)) := memLp_id_gaussianReal' 2 (by simp)
  exact ⟨h.integrable one_le_two, integral_id_gaussianReal⟩

lemma gauss_second (d : ℕ) (D : ℝ≥0) :
    Integrable (fun z : ℝ => z^2) (gaussianReal 0 (d * D)) ∧
    (∫ z, z^2 ∂gaussianReal 0 (d * D)) = (d : ℝ) * D := by
  have h : MemLp id 2 (gaussianReal 0 (d * D)) := memLp_id_gaussianReal' 2 (by simp)
  refine ⟨h.integrable_sq, ?_⟩
  have he := variance_fun_id_gaussianReal (μ := 0) (v := d * D)
  rw [variance_eq_integral measurable_id'.aemeasurable] at he
  simpa only [integral_id_gaussianReal, sub_zero, NNReal.coe_mul, NNReal.coe_natCast] using he

end TetrominoDeposition.Gaussian
