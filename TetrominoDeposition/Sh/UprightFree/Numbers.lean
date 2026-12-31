/-
Le Chen. T:sh-order, I11b. Thresholds for the free-time penalty. Book, Chapter 20.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Upright.A2

/-- Compare scales on the whole test level, since the score threshold
by itself can be negative. -/
lemma penalty {B T h c₀ d x : ℝ} (hb : 0 < B) (hT : 0 < T)
    (hT' : T ≤ 2*B) (_hd : 0 ≤ d) (hx : B^2*(d-1) ≤ x) (hx0 : 0 ≤ x)
    (hbig : 1 ≤ (h-c₀)/2+(d-1)/8) :
    ((h-c₀)/2+(d-1)/8)*T ≤ (h-c₀)*B + x/(2*T) := by
  have hz : 0 ≤ (h-c₀)/2+(d-1)/8 := by linarith only [hbig]
  have hm : B*(d-1)/4 ≤ x/(4*B) := by
    rw [le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) hx
  have ht : x/(4*B) ≤ x/(2*T) :=
    div_le_div_of_nonneg_left hx0 (by positivity) (by linarith only [hT'])
  refine (mul_le_mul_of_nonneg_left hT' hz).trans ?_
  linarith only [hm.trans ht]

/-- Below level one, the probability bound alone pays for the tail. -/
lemma absorb_tail {C c L : ℝ} (hC : 0 < C) (hc : 0 < c) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ h d p : ℝ, p ≤ 1 →
      (1 ≤ ((h-1)-L)/2+(d-1)/8 →
        p ≤ 2*(C*Real.exp (-(c*(((h-1)-L)/2+(d-1)/8))))) →
      p ≤ min 1 (K * Real.exp (-(c/2)*h-(c/8)*d)) := by
  let A := max (2*C) (Real.exp c)
  let b := c*((1+L)/2+1/8)
  have ha : 0 < A := (mul_pos zero_lt_two hC).trans_le (le_max_left _ _)
  refine ⟨A*Real.exp b+1, le_add_of_nonneg_left (mul_pos ha (Real.exp_pos b)).le, ?_⟩
  intro h d p hp htail
  refine le_min hp ?_
  let z := ((h-1)-L)/2+(d-1)/8
  have he : -(c*z) = b + (-(c/2)*h-(c/8)*d) := by
    unfold z b
    ring
  suffices ht : p ≤ A*Real.exp (-(c*z)) by
    rw [he, Real.exp_add, ← mul_assoc] at ht
    exact ht.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (Real.exp_pos _).le)
  by_cases hz : 1 ≤ z
  · refine (htail hz).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
  have hl : 1 ≤ Real.exp c * Real.exp (-(c*z)) := by
    rw [← Real.exp_add, Real.one_le_exp_iff]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_ge hz) hc.le]
  exact (hp.trans hl).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.exp_pos _).le)

end TetrominoDeposition.Sh.Upright.A2
