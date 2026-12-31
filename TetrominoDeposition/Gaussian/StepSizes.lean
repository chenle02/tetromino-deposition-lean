/-
Le Chen. Scaling the three pointwise Taylor errors. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.MeanBudget
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

variable {τ h : ℝ}

lemma root_div (ht : 0 < τ) {r : ℝ} (hr : r ≤ τ^3) :
    r / τ^2 ≤ τ := by
  rw [div_le_iff₀ (sq_pos_of_pos ht)]
  exact hr.trans_eq (by ring)

lemma step_sizes (ht : 0 < τ) (htu : τ ≤ 1) (hh : 0 < h)
    (hr : Real.sqrt h ≤ τ ^ 3) {y z u v : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : |y| ≤ u * Real.sqrt h) (hz : |z| ≤ v * τ^3) :
    |y|^3 / τ^2 + |y| *(h/τ) + |z| / τ^2 * y^2 / 2 ≤
      3 * (1 + u^4 + v^4) * (h*τ) := by
  have h2 : y^2 ≤ u^2 * h := by
    have hc := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rwa [sq_abs,mul_pow,Real.sq_sqrt hh.le] at hc
  have h1 : |y| ≤ u * τ^3 := hy.trans (mul_le_mul_of_nonneg_left hr hu)
  have hc : |y|^3 / τ^2 ≤ u^3 * (h*τ) := by
    rw [div_le_iff₀ (sq_pos_of_pos ht),pow_succ,sq_abs]
    exact (mul_le_mul h2 h1 (abs_nonneg y) (by positivity)).trans_eq (by ring)
  have hl : |y| *(h/τ) ≤ u * (h*τ) := by
    rw [← mul_div_assoc,div_le_iff₀ ht]
    have hy' := h1.trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one ht.le htu (by decide : 2 ≤ 3)) hu)
    exact (mul_le_mul_of_nonneg_right hy' hh.le).trans_eq (by ring)
  have hq : |z| / τ^2 * y^2 / 2 ≤ v*u^2 * (h*τ)/2 := by
    have hz' : |z| / τ^2 ≤ v * τ := (div_le_iff₀ (sq_pos_of_pos ht)).mpr
      (hz.trans_eq (by ring))
    exact div_le_div_of_nonneg_right ((mul_le_mul hz' h2 (sq_nonneg _) (by positivity)).trans_eq
      (by ring)) (by norm_num)
  have hpoly : u^3 + u + v*u^2/2 ≤ 3*(1 + u^4 + v^4) := by
    nlinarith only [sq_nonneg (u-1),sq_nonneg (u^2-u),sq_nonneg (u^2-1),
      sq_nonneg (v-u^2),sq_nonneg (v^2-1),sq_nonneg (u^2),sq_nonneg (v^2)]
  linarith only [hc,hl,hq,mul_le_mul_of_nonneg_right hpoly (mul_pos hh ht).le]

end TetrominoDeposition.Gaussian
