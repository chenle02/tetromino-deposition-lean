/-
Le Chen. Cost of testing the profile on a single interval. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.LocalOuter

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : LocalData Ω} {μ : Gaussian.Law} [IsProbabilityMeasure μ] {α : unitInterval}
  {t : ℕ} {s : Time} {y : ℤ} {c ε q p M A B K z m C : ℝ}

def oscWeight (k : ℕ) := 1 / ((k:ℝ)+1)^2

lemma weight_sum : Summable oscWeight := by
  have h := (Real.summable_one_div_nat_add_rpow 1 2).mpr (by norm_num)
  unfold oscWeight
  simpa only [Real.rpow_two,sq_abs] using h

lemma split_power {x : ℝ} (hx : 1 ≤ x) (hz : 1 ≤ z) (hM : 0 < M) :
    (x*z) ^ (-(M+2)) ≤ (1/x^2) * z^(-M) := by
  have hx' : 0 < x := by linarith
  have hz' : 0 < z := by linarith
  rw [Real.mul_rpow hx'.le hz'.le]
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · rw [one_div,← Real.rpow_two,← Real.rpow_neg hx'.le]
    exact Real.rpow_le_rpow_of_exponent_le hx (by linarith)
  · exact Real.rpow_le_rpow_of_exponent_le hz (by linarith)

lemma osc_ratio {x u : ℝ} (hA : 1 ≤ A) (hB : 1 ≤ B) (hx : 1 ≤ x)
    (hz : 1 ≤ z) (hM : 0 < M) (hu : 0 ≤ u) (hu' : u ≤ 2*(x*z*B^2)) :
    (Real.sqrt u / (x*z*B/(4*A))) ^ (2*(M+2)) ≤
      (2*(4*A)^2)^(M+2) * ((1/x^2) * z^(-M)) := by
  have ha : 0 < A := by linarith
  have hb : 0 < B := by linarith
  have hxp : 0 < x := by linarith
  have hzp : 0 < z := by linarith
  rw [Real.rpow_mul (by positivity),Real.rpow_two,div_pow,Real.sq_sqrt hu]
  have step : u / (x*z*B/(4*A))^2 ≤ 2*(4*A)^2 / (x*z) := by
    exact (div_le_div_of_nonneg_right hu' (sq_nonneg _)).trans_eq (by field_simp)
  refine (Real.rpow_le_rpow (by positivity) step (by positivity : 0 ≤ M+2)).trans ?_
  rw [Real.div_rpow (by positivity) (by positivity), div_eq_mul_inv,
    ← Real.rpow_neg (by positivity)]
  exact mul_le_mul_of_nonneg_left (split_power hx hz hM) (by positivity)

end TetrominoDeposition.Endgame
