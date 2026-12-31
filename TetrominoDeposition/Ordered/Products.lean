module

public import TetrominoDeposition.Ordered.Savings

@[expose] public section
noncomputable section

open MeasureTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n L H d ε η c M S D R C q θ γ : ℝ} {m b J : ℕ}

lemma lowered_product (hn : 1 ≤ n) {a b x y z : ℝ} (hx : 0 ≤ x)
    (ha : x ≤ n^a) (hb : y ≤ n^b) (hz : a+b ≤ z) : x*y ≤ n^z := by
  refine (mul_le_mul_of_nonneg_left hb hx).trans ?_
  apply (mul_le_mul_of_nonneg_right ha (Real.rpow_nonneg (zero_le_one.trans hn) b)).trans
  rw [← Real.rpow_add (zero_lt_one.trans_le hn)]
  exact Real.rpow_le_rpow_of_exponent_le hn hz

lemma loss_product (hn : 1 ≤ n) (hg : 0 < γ) (hd : 4*γ ≤ d) (hS : 0 ≤ S)
    (hs : S ≤ n^γ) (hr : R ≤ n^(-d)) :
    2*R*S ≤ 2*n^(-γ) := by
  rw [mul_assoc, mul_comm R S]
  exact mul_le_mul_of_nonneg_left (lowered_product hn hS hs hr (by linarith)) (by norm_num)

lemma exception_bound (hn : 1 ≤ n) (hg : 0 < γ) (hd : 4*γ ≤ d) (hd' : d ≤ 1)
    (hc : 0 ≤ c) (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hc' : c ≤ n^(6:ℕ)) (hM' : M ≤ n) (hS' : S ≤ n^γ) (hD : D ≤ n^(-d))
    (hη : η ≤ n^(-19:ℝ)) (he : (2*ε)^m ≤ n^(-19:ℝ)) :
    exceptionalCost m ε η c M S D ≤ 7 * n^(-d/2) := by
  have hx : S*D ≤ n^(-d/2) := lowered_product hn hS hS' hD (by linarith)
  have hf : c^2 * M^2 ≤ n^(14:ℝ) := by
    have hu := mul_le_mul (pow_le_pow_left₀ hc hc' 2) (pow_le_pow_left₀ hM hM' 2)
      (sq_nonneg _) (sq_nonneg _)
    refine hu.trans_eq ?_
    rw [show (14:ℝ) = ((14:ℕ):ℝ) by norm_num, Real.rpow_natCast]
    ring
  have ht : c^2 * M^2 * (η + 4*(2*ε)^m) ≤ 5 * n^(-d/2) := by
    have hu : η + 4*(2*ε)^m ≤ 5*n^(-19:ℝ) := by linarith
    have ha : 0 ≤ c^2 * M^2 := by positivity
    apply (mul_le_mul_of_nonneg_left hu ha).trans
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (lowered_product hn ha hf le_rfl (by linarith))
      (by norm_num)
  unfold exceptionalCost
  linarith

end TetrominoDeposition.Ordered
