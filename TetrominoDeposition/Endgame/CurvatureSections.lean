/-
Le Chen. Bounds on the second-derivative integrals at fixed clock histories. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureFourth
public import TetrominoDeposition.Endgame.CurvatureEnvelope
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {ν : Gaussian.Law} [IsProbabilityMeasure ν] {d : ℝ≥0} {f : Ω × Profile ℝ → ℝ}

def test (r : ℕ) (v : ℝ) (X : Profile ℝ) := deltaWalk r X ^ 2 - 2 * r * v

lemma test_second (hw : Gaussian.Walk ν d) (r : ℕ) :
    Integrable (fun X => (test r d X)^2) ν ∧
    (∫ X, (test r d X)^2 ∂ν) ≤ fourth d * r^2 := by
  let Y := fun X => deltaWalk r X ^ 2
  have hm : Measurable Y := by unfold Y deltaWalk; fun_prop
  have h : MemLp Y 2 ν :=
    (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (delta_fourth hw r).1
  refine ⟨(h.sub (memLp_const _)).integrable_sq, ?_⟩
  have he : (∫ X, Y X ∂ν) = 2 * r * d := (delta_second hw r).2
  have hb := variance_le_expectation_sq (μ := ν) hm.aestronglyMeasurable
  rw [variance_eq_integral hm.aemeasurable, he] at hb
  exact hb.trans (delta_fourth hw r).2

def row (ν : Gaussian.Law) (d : ℝ≥0) (f : Ω × Profile ℝ → ℝ) (k : ℕ) (w : Ω) :=
  ∫ X, f (w, X) * test k d X ∂ν

def budget (ν : Gaussian.Law) (d : ℝ≥0) (f : Ω × Profile ℝ → ℝ) (N : Ω → ℕ) (w : Ω) :=
  (∫ X, f (w, X)^2 ∂ν) + fourth d * (N w : ℝ)^2

omit [MeasurableSpace Ω] in
lemma row_le (hw : Gaussian.Walk ν d) (w : Ω)
    (hf : Integrable (fun X => f (w, X)^2) ν) {N : Ω → ℕ} {k : ℕ} (hk : k ≤ N w) :
    ‖row ν d f k w‖ ≤ budget ν d f N w := by
  obtain ⟨hi, hb⟩ := test_second hw k
  apply (norm_integral_le_of_norm_le (hf.add hi) ?_).trans
  · simp only [Pi.add_apply]
    rw [integral_add hf hi]
    unfold budget
    exact add_le_add le_rfl (hb.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hk) 2) (fourth_pos d).le))
  · filter_upwards with X
    rw [Real.norm_eq_abs, abs_mul]
    change |f (w, X)| * |test k d X| ≤ f (w, X)^2 + (test k d X)^2
    nlinarith only [sq_nonneg (|f (w, X)| - |test k d X|), sq_abs (f (w, X)),
      sq_abs (test k d X), sq_nonneg (test k d X), sq_nonneg (f (w,X))]

omit [IsProbabilityMeasure P] in
lemma budget_int {D : LocalData Ω} {t : ℕ} {N : Ω → ℕ}
    (h : Covers P D t N) (d : ℝ≥0) (hf : MemLp f 2 (P.prod ν)) :
    Integrable (budget ν d f N) P := by
  have hn : Integrable (fun w => (N w : ℝ)^2) P := by
    have hm : Measurable (fun w => (N w : ℝ)) :=
      (measurable_of_countable (fun n : ℕ => (n:ℝ))).comp h.meas
    refine (h.exp 2).mono' (hm.pow_const 2).aestronglyMeasurable ?_
    filter_upwards with w
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), two_mul, Real.exp_add, ← sq]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _)
      (by linarith only [Real.add_one_le_exp (N w)]) 2
  exact hf.integrable_sq.integral_prod_left.add (hn.const_mul _)

lemma test_product (hw : Gaussian.Walk ν d) (hf : MemLp f 2 (P.prod ν)) (r : ℕ) :
    Integrable (fun w => f w * test r d w.2) (P.prod ν) :=
  hf.integrable_mul ((square_mem P hw r).sub (memLp_const _))

lemma integral_row (hw : Gaussian.Walk ν d) (hf : MemLp f 2 (P.prod ν)) (r : ℕ) :
    (∫ w, row ν d f r w ∂P) = covariance f (squareInc r) (P.prod ν) := by
  rw [covariance_eq_sub hf (square_mem P hw r), square_mean P hw r]
  refine (integral_prod _ (test_product hw hf r)).symm.trans ?_
  have h₁ : Integrable (fun w => f w * (deltaWalk r w.2)^2) (P.prod ν) :=
    hf.integrable_mul (square_mem P hw r)
  simp only [test, mul_sub, Pi.mul_apply, squareInc]
  rw [integral_sub h₁ ((hf.integrable one_le_two).mul_const _), integral_mul_const]

end TetrominoDeposition.Endgame.Curvature
