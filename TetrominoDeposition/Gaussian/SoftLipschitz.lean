/-
Le Chen. Derivatives and Lipschitz bounds for the last offer. Book, Chapter 16. The comparison
follows sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.Soft
public import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Algebra.Order.Group.Pointwise.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Gaussian

lemma soft_change_le {f f' : ℝ → ℝ} {x y C : ℝ} (hd : ∀ t, HasDerivAt f (f' t) t)
    (hb : ∀ t, |t-y| ≤ |x-y| → |f' t| ≤ C) : |f x - f y| ≤ C * |x-y| := by
  have h := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f := f) (f' := f')
    (s := uIcc y x) (C := C) (x := y) (y := x)
    (fun t _ => (hd t).hasDerivWithinAt)
    (fun t ht => by rw [Real.norm_eq_abs]; exact hb t (abs_sub_left_of_mem_uIcc ht))
    (convex_uIcc y x) left_mem_uIcc right_mem_uIcc
  simpa only [Real.norm_eq_abs] using h

variable {τ A : ℝ}

lemma soft_deriv (ht : 0 < τ) (ha : 0 < A) (x : ℝ) :
    HasDerivAt (soft τ A) (share τ A x) x := by
  have h := ((hasDerivAt_id' x).div_const τ).exp
  have hp := add_pos ha (Real.exp_pos (x / τ))
  unfold soft share
  convert ((h.const_add A).log hp.ne').const_mul τ using 1
  field_simp

lemma share_deriv (ht : 0 < τ) (ha : 0 < A) (x : ℝ) :
    HasDerivAt (share τ A) (bend τ A x) x := by
  have h := ((hasDerivAt_id' x).div_const τ).exp
  have hp := add_pos ha (Real.exp_pos (x / τ))
  unfold bend share
  convert h.fun_div (h.const_add A) hp.ne' using 1
  field_simp

lemma soft_lip (ht : 0 < τ) (ha : 0 < A) (x y : ℝ) :
    |soft τ A x - soft τ A y| ≤ |x-y| := by
  have h := soft_change_le (x := x) (y := y) (C := 1) (f' := share τ A)
    (soft_deriv ht ha) (fun t _ => by
      obtain ⟨h₀,h₁⟩ := share_bounds ht ha t
      rwa [abs_of_nonneg h₀])
  simpa only [one_mul] using h

lemma share_lip (ht : 0 < τ) (ha : 0 < A) (x y : ℝ) :
    |share τ A x - share τ A y| ≤ |x-y| / τ := by
  have h := soft_change_le (x := x) (y := y) (C := 1/τ) (f' := bend τ A)
    (share_deriv ht ha) (fun t _ => bend_bounds ht ha t)
  exact h.trans_eq (by ring)

lemma bend_lip (ht : 0 < τ) (ha : 0 < A) (x y : ℝ) :
    |bend τ A x - bend τ A y| ≤ |x-y| / τ^2 := by
  have hs : |1 - share τ A x - share τ A y| ≤ 1 := by
    obtain ⟨hx,hx'⟩ := share_bounds ht ha x
    obtain ⟨hy,hy'⟩ := share_bounds ht ha y
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have he : bend τ A x - bend τ A y =
      (share τ A x - share τ A y) * (1 - share τ A x - share τ A y) / τ := by
    unfold bend
    ring
  rw [he, abs_div, abs_mul, abs_of_pos ht]
  calc
    _ ≤ (|x-y| / τ) / τ := div_le_div_of_nonneg_right
      ((mul_le_of_le_one_right (abs_nonneg _) hs).trans (share_lip ht ha x y)) ht.le
    _ = _ := by rw [div_div, sq]

end TetrominoDeposition.Gaussian
