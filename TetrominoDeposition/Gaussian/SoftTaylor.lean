/-
Le Chen. Taylor bound for the last offer. Book, Chapter 16. The comparison follows sections 32
and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.SoftLipschitz
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Gaussian

variable {τ A : ℝ}

lemma share_taylor (ht : 0 < τ) (ha : 0 < A) (x y : ℝ) :
    |share τ A (x+y) - share τ A x - bend τ A x*y| ≤ |y|^2 / τ^2 := by
  let f := fun t : ℝ => share τ A (x+t) - share τ A x - bend τ A x*t
  let g := fun t : ℝ => bend τ A (x+t) - bend τ A x
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hs := (share_deriv ht ha (x+t)).comp_const_add x t
    exact (hs.sub_const (share τ A x)).sub (hasDerivAt_const_mul (bend τ A x))
  have hb (t : ℝ) (h : |t-0| ≤ |y-0|) : |g t| ≤ |y| / τ^2 := by
    simp only [sub_zero] at h
    exact (bend_lip ht ha (x+t) x).trans
      (div_le_div_of_nonneg_right (by rwa [add_sub_cancel_left]) (sq_nonneg _))
  have he := soft_change_le (x := y) (y := 0) (f' := g) hd hb
  simp only [f, add_zero, mul_zero, sub_zero, sub_self] at he
  exact he.trans_eq (by ring)

/-- Applying the mean value theorem twice suffices for a cubic bound. -/
lemma soft_taylor (ht : 0 < τ) (ha : 0 < A) (x y : ℝ) :
    |soft τ A (x+y) - soft τ A x - share τ A x*y - bend τ A x*y^2/2| ≤ |y|^3 / τ^2 := by
  let f := fun t : ℝ => soft τ A (x+t) - soft τ A x - share τ A x*t - bend τ A x*t^2/2
  let g := fun t : ℝ => share τ A (x+t) - share τ A x - bend τ A x*t
  have hd (t : ℝ) : HasDerivAt f (g t) t := by
    have hs := (soft_deriv ht ha (x+t)).comp_const_add x t
    have hq : HasDerivAt (fun s : ℝ => bend τ A x*s^2/2) (bend τ A x*t) t := by
      convert ((hasDerivAt_pow 2 t).const_mul (bend τ A x)).div_const 2 using 1
      norm_num
      ring
    exact ((hs.sub_const (soft τ A x)).sub (hasDerivAt_const_mul (share τ A x))).sub hq
  have hb (t : ℝ) (h : |t-0| ≤ |y-0|) : |g t| ≤ |y|^2 / τ^2 := by
    simp only [sub_zero] at h
    exact (share_taylor ht ha x t).trans
      (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg t) h 2) (sq_nonneg _))
  have he := soft_change_le (x := y) (y := 0) (f' := g) hd hb
  simp only [f, add_zero, mul_zero, sub_zero, sub_self,
    zero_pow (by decide : (2 : ℕ) ≠ 0), zero_div] at he
  exact he.trans_eq (by ring)

end TetrominoDeposition.Gaussian
