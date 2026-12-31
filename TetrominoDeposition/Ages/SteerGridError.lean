/-
Le Chen. Separate allowances for the score loss and displacement error. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.SteerGridCount
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {c C V J L t w R : ℝ}

/-- The fourth term of the exponential series offsets the quadratic
number of intervals, leaving a summable error in the level. -/
lemma steer_grid_exp (ht : 0 < t) (hL : 1 ≤ c*L) (hJ : 4608*J*C ≤ c*L) :
    J*t^2*C*Real.exp (-c*(L*t)) ≤ 1/(192*t^2) := by
  have hx : 0 < c*(L*t) := by
    rw [← mul_assoc]
    exact mul_pos (zero_lt_one.trans_le hL) ht
  have he : (c*(L*t))^4/24 ≤ Real.exp (c*(L*t)) := by
    simpa only [show (4:ℕ).factorial = 24 from rfl, Nat.cast_ofNat] using
      Real.pow_div_factorial_le_exp _ hx.le 4
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_div_iff₀ (Real.exp_pos _) (by positivity),
    one_mul]
  apply le_trans _ he
  have h := hJ.trans (le_self_pow₀ hL (by decide : (4:ℕ) ≠ 0))
  linarith only [mul_le_mul_of_nonneg_right h (pow_nonneg ht.le 4)]

lemma steer_grid_variance (hc : 0 < c) (ht : 0 < t) (hw : 0 < w)
    (hn : 1 ≤ J*t^2) (hJ : 3072*(C^2+V^2) ≤ c^2*J)
    (hR : c*(J*t^2)*w/4 ≤ R) :
    ((C*w)^2 + J*t^2*(V*w)^2)/R^2 ≤ 1/(192*t^2) := by
  have hp : 0 < c*(J*t^2)*w/4 := div_pos
    (mul_pos (mul_pos hc (zero_lt_one.trans_le hn)) hw) (by norm_num)
  have hnum : (C*w)^2 + J*t^2*(V*w)^2 ≤ J*t^2*(C^2+V^2)*w^2 := by
    linarith only [le_mul_of_one_le_left (sq_nonneg (C*w)) hn]
  rw [div_le_div_iff₀ (pow_pos (hp.trans_le hR) _) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_right hnum (by positivity)).trans ?_
  apply le_trans _ (pow_le_pow_left₀ hp.le hR 2)
  have h := mul_le_mul_of_nonneg_right hJ (mul_nonneg
    (mul_nonneg (zero_le_one.trans hn) (sq_nonneg t)) (sq_nonneg w))
  linarith only [h]

lemma steer_grid_error (hc : 0 < c) (ht : 1 ≤ t) (hw : 0 < w)
    (hn : 1 ≤ J*t^2) (hJ : 3072*(C^2+V^2) ≤ c^2*J)
    (hL : 1 ≤ c*L) (hL' : 4608*J*C ≤ c*L) (hR : c*(J*t^2)*w/4 ≤ R) :
    J*t^2*C*Real.exp (-c*(L*t)) + ((C*w)^2 + J*t^2*(V*w)^2)/R^2 ≤
      1/(48*t*(t+1)) := by
  have hp := zero_lt_one.trans_le ht
  refine (add_le_add (steer_grid_exp hp hL hL')
    (steer_grid_variance hc hp hw hn hJ hR)).trans ?_
  rw [← add_div, div_le_div_iff₀ (by positivity) (by positivity)]
  linarith only [mul_le_mul_of_nonneg_left ht hp.le]

end TetrominoDeposition.Ages.Diagram
