/-
Le Chen. Spatial oscillations on the integer line. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Cell.SpatialOscillationTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical Endgame Gaussian

namespace SpatialOscillation

variable {p : ℕ}

lemma max_power {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : x ≤ max a b) : x^p ≤ a^p + b^p := by
  rcases le_max_iff.mp h with h | h
  · exact (pow_le_pow_left₀ hx h p).trans (le_add_of_nonneg_right (pow_nonneg hb _))
  · exact (pow_le_pow_left₀ hx h p).trans (le_add_of_nonneg_left (pow_nonneg ha _))

lemma sum_power {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x+y)^p ≤ (9/8:ℝ)^p*x^p + 9^p*y^p := by
  rw [← mul_pow, ← mul_pow]
  apply max_power (by positivity) (by positivity) (by positivity)
  rcases le_total (8*y) x with h | h
  · exact le_max_of_le_left (by linarith)
  · exact le_max_of_le_right (by linarith)

def budget (K : ℕ → ℝ) (p : ℕ) : ℝ := 16 * 9^p * max (K p) 1

lemma budget_pos (K : ℕ → ℝ) (p : ℕ) : 0 < budget K p := by
  unfold budget
  positivity

lemma budget_base (K : ℕ → ℝ) (p : ℕ) : K p + K p ≤ budget K p := by
  have h := mul_le_mul_of_nonneg_right (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 9) (n := p))
    (by positivity : 0 ≤ max (K p) 1)
  unfold budget
  linarith [le_max_left (K p) 1, le_max_right (K p) 1]

lemma coefficient (hp : 4 ≤ p) :
    2*(9/8:ℝ)^p ≤ 7/8 * Real.sqrt 2 ^ p := by
  have hl : (9/8:ℝ) ≤ 4/5 * Real.sqrt 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num), Real.sqrt_nonneg 2]
  have hc : 2 * (4/5:ℝ)^p ≤ 7/8 := by
    have hh := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 4/5) (by norm_num) hp
    linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hl p)
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [mul_pow, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right hc (by positivity)

end SpatialOscillation

end TetrominoDeposition.Cell
