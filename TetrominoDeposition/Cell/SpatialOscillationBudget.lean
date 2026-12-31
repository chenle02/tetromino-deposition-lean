/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationPowers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

namespace SpatialOscillation

lemma budget_step (K : ℕ → ℝ) {p : ℕ} (hp : 4 ≤ p) (n : ℕ) :
    (9/8:ℝ)^p * (budget K p * Real.sqrt n ^ p) + 9^p * (K p * Real.sqrt n ^ p) +
    ((9/8:ℝ)^p * (budget K p * Real.sqrt n ^ p) + 9^p * (K p * Real.sqrt n ^ p)) ≤
      budget K p * Real.sqrt ((↑(2*n : ℕ)):ℝ) ^ p := by
  have h₁ := mul_le_mul_of_nonneg_right (coefficient hp) (budget_pos K p).le
  have h₂ : 2 * 9^p * K p ≤ budget K p / 8 := by
    unfold budget
    linarith [mul_le_mul_of_nonneg_left (le_max_left (K p) 1) (by positivity : (0:ℝ) ≤ 9^p)]
  have h₃ := mul_le_mul_of_nonneg_right
    (one_le_pow₀ (show 1 ≤ Real.sqrt 2 by
      nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2), Real.sqrt_nonneg 2]) (n := p))
    (budget_pos K p).le
  have hh : (9/8:ℝ)^p * budget K p + 9^p * K p +
      ((9/8:ℝ)^p * budget K p + 9^p * K p) ≤ budget K p * Real.sqrt 2 ^ p := by
    linarith
  rw [Nat.cast_mul, Nat.cast_ofNat, Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 2), mul_pow]
  convert mul_le_mul_of_nonneg_right hh (by positivity : 0 ≤ Real.sqrt n ^ p) using 1 <;> ring

end SpatialOscillation

end TetrominoDeposition.Cell
