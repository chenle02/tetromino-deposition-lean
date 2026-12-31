module

public import TetrominoDeposition.Ordered.PolynomialTarget
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n L H d ε η c M S D R C q θ γ : ℝ} {m b J : ℕ}

/-- Direct parameter calculation, including both time inequalities. -/
lemma weight_parameters : WeightParameters := by
  intro a b c₁ ha hb hc
  let e := min a (1-2*b)
  let r := min (1/4) (c₁/3)
  have he : 0 < e := lt_min ha (by linarith)
  have hr : 0 < r := lt_min (by norm_num) (by linarith)
  have hr' : r ≤ 1/4 := min_le_left _ _
  have hr'' : r ≤ c₁/3 := min_le_right _ _
  have he' : e ≤ 1-2*b := min_le_right _ _
  have hg : e*r / 16 ≤ e/64 := by linarith [mul_le_mul_of_nonneg_left hr' he.le]
  refine ⟨he, hr, hr', lt_min ?_ ?_, ?_, ?_, hg, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · change r < 1/2
    linarith
  · change r < 2*c₁/3
    linarith
  · exact div_pos (mul_pos he hr) (by norm_num)
  · change e*r/16 = e * min (r/16) (r/8)
    rw [min_eq_left (by linarith : r/16 ≤ r/8)]
    ring
  · change e*r/16 + 2*b < 1
    linarith
  · ring
  · exact div_le_div_of_nonneg_left (mul_pos he hr).le (by norm_num) (by norm_num)
  · change -c₁ + r + r/2 ≤ -c₁/2
    linarith
  · change 0 < 1-r/2
    linarith
  · change 1-r/2 < 1-r/4
    linarith
  · change 1-r/4 < 6
    linarith
  · intro n hn
    change n ≤ n ^ (1+r) ∧ n ^ (1+r) ≤ n ^ (5/4 : ℝ)
    constructor
    · simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le hn (show (1:ℝ) ≤ 1+r by linarith)
    · exact Real.rpow_le_rpow_of_exponent_le hn (by linarith)

end TetrominoDeposition.Ordered
