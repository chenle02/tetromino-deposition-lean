/-
Le Chen. Cost of the finite menu at one switch. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Contacts.AccumulateBudget

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

/-- The upper bound for the centre offset allows rounding C R up.
The inverse success probability contributes exactly exp z. -/
lemma menu_coeff {m d : ℕ} {R C : ℝ} (z : ℝ) (hR : 1 ≤ R)
    (hm : (m : ℝ) ≤ R) (hd : (d : ℝ) ≤ C * R + 1) :
    (ENNReal.ofReal (Real.exp (-z)))⁻¹ *
        ((m : ℝ≥0∞) * ((2*d+1 : ℕ) : ℝ≥0∞)) ≤
      ENNReal.ofReal ((2 * C + 3) * R^2 * Real.exp z) := by
  have hd' : 2 * (d : ℝ) + 1 ≤ (2 * C + 3) * R := by linarith only [hd,hR]
  have hcost := mul_le_mul hm hd' (by positivity) (zero_le_one.trans hR)
  rw [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg,
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  push_cast
  refine (mul_le_mul_of_nonneg_left hcost (Real.exp_nonneg z)).trans ?_
  exact le_of_eq (by ring)

lemma menu_offset {R C : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) :
    (⌈C * R⌉₊ : ℝ) ≤ C * R + 1 :=
  (Nat.ceil_lt_add_one (mul_nonneg hC (zero_le_one.trans hR))).le

/-- On the final cuts the identity change costs one and fits the same budget. -/
lemma one_le_menu_budget {R C z : ℝ} (hR : 1 ≤ R) (hC : 0 ≤ C) (hz : 0 ≤ z) :
    (1 : ℝ≥0∞) ≤ ENNReal.ofReal ((2 * C + 3) * R^2 * Real.exp z) := by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by linarith only [hC]) (one_le_pow₀ hR)) (Real.one_le_exp hz))

end TetrominoDeposition.Sh.Contacts
