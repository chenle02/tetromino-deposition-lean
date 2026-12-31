/-
Le Chen. Numerical bounds for the second moment of the half range. Book, Chapter 7.
-/
module

public import Mathlib.Algebra.Order.Floor.Semiring
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring

/-- Bound the exponential tail threshold throughout a block, including
the last launch after rounding the block length up. -/
lemma spread_threshold (L : ℕ) (hL : 3 ≤ L) (p : ℝ) (hp : 0 < p) (hp' : p ≤ 1)
    (k : ℕ) (hk : k ≤ ⌈2 * (L : ℝ) * ((L : ℝ) - 1) / p⌉₊) :
    0 ≤ Real.log L + 24 * Real.exp 1 * k / L ∧
      Real.log L + 24 * Real.exp 1 * k / L + Real.sqrt 2 ≤ 145 * (L : ℝ) / p := by
  have h₃ : (3 : ℝ) ≤ L := by exact_mod_cast hL
  have h₁ : (1 : ℝ) ≤ L := by linarith only [h₃]
  have hl := zero_lt_one.trans_le h₁
  refine ⟨add_nonneg (Real.log_nonneg h₁) (by positivity), ?_⟩
  have hlog : Real.log L + Real.sqrt 2 ≤ (L : ℝ) / p := by
    have hhalf := Real.log_le_sub_one_of_pos (show 0 < (L : ℝ) / 2 by positivity)
    rw [Real.log_div hl.ne' (by norm_num : (2 : ℝ) ≠ 0)] at hhalf
    have hs : Real.sqrt 2 ≤ 3/2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    refine le_trans ?_ (le_div_self hl.le hp hp')
    linarith only [h₃, hhalf, hs, Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hcount : (k : ℝ) * p ≤ 2 * (L : ℝ)^2 := by
    have hc : 0 ≤ 2 * (L : ℝ) * ((L : ℝ) - 1) / p :=
      div_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr h₁)) hp.le
    have hk' := le_trans (Nat.cast_le.mpr hk) (Nat.ceil_lt_add_one hc).le
    have hkp := mul_le_mul_of_nonneg_right hk' hp.le
    rw [add_mul, div_mul_cancel₀ _ hp.ne', one_mul] at hkp
    linarith only [hkp, hp', h₃]
  have hterm : 24 * Real.exp 1 * k / L ≤ 144 * (L : ℝ) / p := by
    rw [le_div_iff₀ hp, div_mul_eq_mul_div, div_le_iff₀ hl]
    have he := mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le
      (show 0 ≤ (k : ℝ) * p by positivity)
    linarith only [he, hcount]
  calc
    _ = Real.log L + Real.sqrt 2 + 24 * Real.exp 1 * k / L := by ring
    _ ≤ (L : ℝ) / p + 144 * (L : ℝ) / p := add_le_add hlog hterm
    _ = _ := by ring

/-- Weighted square estimate for the fresh contribution and the old
half range on the failure event. -/
lemma spread_add_sq (a b : ℝ) :
    (a+b)^2 ≤ (1 + 71/29)*a^2 + (1 + 29/71)*b^2 := by
  have e : (1 + 71/29)*a^2 + (1 + 29/71)*b^2 - (a+b)^2 =
      (71*a - 29*b)^2 / (71*29) := by ring
  rw [← sub_nonneg, e]
  exact div_nonneg (sq_nonneg _) (by norm_num)

/-- The factor one half on the old squared range is the conditional
failure probability bound. -/
lemma spread_step_bound (u : ℝ) :
    (1 + 71/29)*(290*u)^2 + (1 + 29/71)*(1000*u)^2/2 ≤ 10^6*u^2 := by
  calc
    _ = (70590000/71 : ℝ) * u^2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)

end TetrominoDeposition.Ring
