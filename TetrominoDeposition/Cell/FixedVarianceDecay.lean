/-
Le Chen. Variance and the physical scale at fixed fraction. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.FixedVarianceTarget
public import TetrominoDeposition.Cell.LayerMoment

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame

namespace FixedVariance

def weight (A a : ℝ) := max 1 (A * 24 / a^4)

lemma weight_one (A a : ℝ) : 1 ≤ weight A a := le_max_left _ _

lemma decay {A a B t : ℝ} (hA : 0 < A) (ha : 0 < a) (hB : 0 < B) (ht : B^2 < t) :
    A * Real.exp (-(a * (Real.sqrt t / B))) ≤
      weight A a * (B^2)^2 * t^(-2:ℝ) := by
  have ht₀ : 0 < t := (sq_nonneg _).trans_lt ht
  have hh := Real.pow_div_factorial_le_exp (a * (Real.sqrt t / B)) (by positivity) 4
  have he : A * Real.exp (-(a * (Real.sqrt t / B))) ≤
      A * ((a * (Real.sqrt t / B))^4 / (↑(Nat.factorial 4):ℝ))⁻¹ := by
    rw [Real.exp_neg]
    exact mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le (by positivity) hh
      |> fun h => by simpa only [one_div] using h) hA.le
  refine he.trans ?_
  rw [Real.rpow_neg ht₀.le, Real.rpow_two, mul_pow, div_pow, show Real.sqrt t ^ 4 = t^2 by
    rw [show 4 = 2 * 2 by rfl, pow_mul, Real.sq_sqrt ht₀.le]]
  have hw : A * 24 / a^4 ≤ weight A a := le_max_right _ _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hw (sq_nonneg _)) (by positivity))
  norm_num [Nat.factorial]
  field_simp
  norm_num

end FixedVariance

end TetrominoDeposition.Cell
