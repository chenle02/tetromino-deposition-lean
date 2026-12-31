/-
Le Chen. Uniform exponential remainder at a small fraction of the given rate. Book,
Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Fixed
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

lemma deficit_remainder (x : ℝ) :
    Real.exp x ≤ 1 + x + x^2 * Real.exp |x| := by
  have h₁ : Real.exp x - 1 ≤ x*Real.exp x := by
    have h := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-x)) (Real.exp_pos x).le
    rw [← Real.exp_add,neg_add_cancel,Real.exp_zero] at h
    linarith only [h]
  have h₂ : x*(Real.exp x - 1) ≤ x^2 * Real.exp |x| := by
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx]
      linarith only [mul_le_mul_of_nonneg_left h₁ hx]
    · have hu : 1 ≤ Real.exp |x| := Real.one_le_exp (abs_nonneg _)
      linarith only [mul_le_mul_of_nonpos_left (Real.add_one_le_exp x) hx,
        mul_le_mul_of_nonneg_left hu (sq_nonneg x)]
  linarith only [h₁,h₂]

lemma deficit_taylor {r τ : ℝ} (hr : 0 < r) (hu : r ≤ 1) (hτ : 0 < τ) (y : ℝ) :
    Real.exp (-(r*τ/2)*y) ≤ 1 + -(r*τ/2)*y + 2*r^2*Real.exp (τ*|y|) := by
  let u := τ*|y|/2
  have hp : 0 ≤ u := by unfold u; positivity
  have hq : u^2 ≤ 2*Real.exp u := by
    linarith only [hp,Real.quadratic_le_exp_of_nonneg hp]
  have he : |-(r*τ/2)*y| = r*u := by
    rw [abs_mul,abs_neg,abs_of_pos (show 0 < r*τ/2 by positivity)]
    unfold u
    ring
  refine (deficit_remainder _).trans (add_le_add le_rfl ?_)
  rw [← sq_abs (-(r*τ/2)*y),he,mul_pow]
  have hb := Real.exp_le_exp.mpr (mul_le_of_le_one_left hp hu)
  refine (mul_le_mul (mul_le_mul_of_nonneg_left hq (sq_nonneg r)) hb
    (Real.exp_pos _).le (by positivity)).trans_eq ?_
  rw [show τ*|y| = u+u by unfold u; ring,Real.exp_add]
  ring

end TetrominoDeposition.Shells.Selected
