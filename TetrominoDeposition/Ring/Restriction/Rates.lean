/-
Le Chen. An exponential tail is below every power. Book, Chapter 17 (the exit probability is
at most C_N j^{-8N}).
-/
module

public import Mathlib.Analysis.SpecialFunctions.Exponential
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ring.Restriction

/-- e^{-cj} ≤ C j^{-a} for every j ≥ 1, with C = k!/c^k and k = ⌈a⌉. -/
lemma exp_le_rpow {c : ℝ} (a : ℝ) (hc : 0 < c) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℝ, 1 ≤ j → Real.exp (-(c*j)) ≤ C * j^(-a) := by
  let k := ⌈a⌉₊
  refine ⟨(k.factorial : ℝ) / c^k,by positivity,fun j hj => ?_⟩
  have hj0 : 0 < j := zero_lt_one.trans_le hj
  have hx : 0 < c*j := mul_pos hc hj0
  have hk := Real.pow_div_factorial_le_exp (c*j) hx.le k
  have step : Real.exp (-(c*j)) ≤ (k.factorial : ℝ) / c^k * j^(-(k:ℝ)) := by
    rw [Real.exp_neg, Real.rpow_neg hj0.le, Real.rpow_natCast]
    have hp : 0 < (c*j)^k / k.factorial := by positivity
    calc (Real.exp (c*j))⁻¹ ≤ ((c*j)^k / k.factorial)⁻¹ := inv_anti₀ hp hk
      _ = (k.factorial : ℝ) / c^k * (j^k)⁻¹ := by rw [mul_pow]; field_simp
  refine step.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  exact Real.rpow_le_rpow_of_exponent_le hj (neg_le_neg (Nat.le_ceil a))

end TetrominoDeposition.Ring.Restriction
