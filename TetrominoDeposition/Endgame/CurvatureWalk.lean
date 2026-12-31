/-
Le Chen. The increment across the clock radius and its exponential moments. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureReach
public import TetrominoDeposition.Gaussian.WalkBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {t : ℕ} {N : Ω → ℕ} {ν : Gaussian.Law} [IsProbabilityMeasure ν]
  {d : ℝ≥0}

lemma delta_law (hw : Gaussian.Walk ν d) (r : ℕ) :
    HasLaw (deltaWalk r) (gaussianReal 0 (((2*r : ℕ) : ℝ≥0) * d)) ν := by
  have hl := Gaussian.walk_segment_law hw (-(r : ℤ)) (2*r)
  rw [show -(r : ℤ) + ((2*r : ℕ) : ℤ) = r by omega] at hl
  exact hl

lemma delta_second (hw : Gaussian.Walk ν d) (r : ℕ) :
    Integrable (fun X => deltaWalk r X ^ 2) ν ∧
    (∫ X, deltaWalk r X ^ 2 ∂ν) = 2 * r * (d : ℝ) := by
  obtain ⟨hi, he⟩ := Gaussian.gauss_second (2*r) d
  have hl := delta_law hw r
  refine ⟨hl.integrable_comp hi,(hl.integral_comp hi.aestronglyMeasurable).trans ?_⟩
  simpa only [Nat.cast_mul, Nat.cast_ofNat] using he

lemma delta_mgf (hw : Gaussian.Walk ν d) (r : ℕ) (z : ℝ) :
    (∫ X, Real.exp (z * deltaWalk r X) ∂ν) =
      Real.exp (((d : ℝ) * z^2) * r) := by
  rw [show (∫ X, Real.exp (z * deltaWalk r X) ∂ν) = mgf (deltaWalk r) ν z from rfl,
    mgf_gaussianReal (delta_law hw r) z]
  push_cast
  congr 1
  ring

def across (N : Ω → ℕ) (w : Ω × Profile ℝ) := deltaWalk (N w.1) w.2

lemma across_meas (hm : Measurable N) : Measurable (across N) := by
  have hi : Measurable (fun p : ℕ × Profile ℝ => deltaWalk p.1 p.2) :=
    measurable_from_prod_countable_right fun n =>
      (measurable_pi_apply (n : ℤ)).sub (measurable_pi_apply (-(n : ℤ)))
  exact hi.comp ((hm.comp measurable_fst).prodMk measurable_snd)

omit [IsProbabilityMeasure P] in
/-- Integrate in the profile first. The variance of the increment across
the interval is 2Nd even though the radius is random on the clock space. -/
lemma Covers.linear_exp (h : Covers P D t N) (hw : Gaussian.Walk ν d) (a z : ℝ) :
    Integrable (fun w => Real.exp (a * N w.1 + z * across N w)) (P.prod ν) := by
  have hm : Measurable (fun w => Real.exp (a * N w.1 + z * across N w)) :=
    ((measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (h.meas.comp measurable_fst))).add
      (measurable_const.mul (across_meas h.meas))).exp
  refine (integrable_prod_iff hm.aestronglyMeasurable).mpr ⟨?_, ?_⟩
  · filter_upwards with ω
    simp only [Real.exp_add, across]
    exact ((delta_law hw (N ω)).integrable_comp
      (integrable_exp_mul_gaussianReal z)).const_mul _
  · refine (h.exp (a + d * z^2)).congr ?_
    filter_upwards with ω
    simp only [across, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    rw [add_mul, Real.exp_add]
    simp_rw [Real.exp_add]
    rw [integral_const_mul, delta_mgf hw]

omit [IsProbabilityMeasure P] in
lemma Covers.exp_abs (h : Covers P D t N) (hw : Gaussian.Walk ν d) (a z : ℝ) :
    Integrable (fun w => Real.exp (a * N w.1 + z * |across N w|)) (P.prod ν) := by
  have hm : Measurable (fun w => Real.exp (a * N w.1 + z * |across N w|)) :=
    ((measurable_const.mul ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (h.meas.comp measurable_fst))).add
      (measurable_const.mul (across_meas h.meas).norm)).exp
  refine ((h.linear_exp hw a z).add (h.linear_exp hw a (-z))).mono'
    hm.aestronglyMeasurable ?_
  filter_upwards with w
  rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  rcases le_total 0 (across N w) with hw | hw
  · rw [abs_of_nonneg hw]
    exact le_add_of_nonneg_right (Real.exp_pos _).le
  · rw [abs_of_nonpos hw, mul_neg, ← neg_mul]
    exact le_add_of_nonneg_left (Real.exp_pos _).le

end TetrominoDeposition.Endgame.Curvature
