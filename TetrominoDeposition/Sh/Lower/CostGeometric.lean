/-
Le Chen. C2 of P:sh-contacts. The large allowance in each failure term costs at most a
geometric factor. Book, Chapter 20. Compare Cell.Competition.cost_tail.
-/
module

public import TetrominoDeposition.Cell.IncrementSupplyClosure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open scoped ENNReal

namespace TetrominoDeposition.Sh.Lower

lemma sum_cost_halves {S : ℝ} (hS : 0 ≤ S) :
    ∑' l : ℕ, ENNReal.ofReal (S * (1/2)^l) = ENNReal.ofReal (2*S) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun l => by positivity)
    (summable_geometric_two.mul_left S), tsum_mul_left, tsum_geometric_two, mul_comm]

/-- Keep D in the cutoff. A large D can allow j below m. -/
lemma cost_cutoff {S D : ℝ} (hS : 0 ≤ S) (hD : 0 ≤ D) {F : ℕ → ℝ≥0∞}
    (h : ∀ j, F j ≤ ENNReal.ofReal (S / 8^j)) (m : ℕ) :
    (∑' j : ℕ, if 8 * 2^m ≤ D * 2^j then F j else 0) ≤
      ENNReal.ofReal (2 * (S * (D * (1/2)^m))) := by
  rw [← sum_cost_halves (by positivity)]
  refine tsum_le_tsum fun j => ?_
  split_ifs with hj
  · refine (h j).trans (ENNReal.ofReal_le_ofReal ?_)
    have hle : (2:ℝ)^m ≤ D * 4^j := by
      have h₂ : (2:ℝ)^j ≤ 4^j := pow_le_pow_left₀ (by norm_num) (by norm_num) j
      have h₃ : (0:ℝ) ≤ 2^m := by positivity
      exact le_trans (by linarith only [h₃,hj] : (2:ℝ)^m ≤ D * 2^j)
        (mul_le_mul_of_nonneg_left h₂ hD)
    have hr : (1/4:ℝ)^j ≤ D * (1/2)^m := by
      rw [one_div_pow,one_div_pow,← div_eq_mul_one_div,div_le_div_iff₀
        (by positivity) (by positivity),one_mul]
      exact hle
    have he : S / 8^j = S * (1/4)^j * (1/2)^j := by
      rw [mul_assoc, ← mul_pow, div_eq_mul_inv, ← inv_pow]; norm_num
    rw [he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hS) (by positivity)
  · exact bot_le

/-- The stretched exponential from the redraw dominates the Q7
exponent. The constant is independent of the clock law and the age. -/
lemma cost_series {J D C c' om η : ℝ}
    (hJ : 0 < J) (hD : 1 ≤ D) (hC : 0 < C) (hc : 0 < c')
    (hom : om < 1) (hη : om < η) :
    ∃ S : ℝ, 0 < S ∧ ∀ F : ℝ → ℝ≥0∞,
      (∀ h : ℝ, 1 ≤ h → F h ≤ ENNReal.ofReal (C * Real.exp (C * h ^ (1-η)))) →
      ∀ j : ℕ, ENNReal.ofReal (J * Real.exp (-c' * ((2 : ℝ)^j)^(1-om))) *
        F (D * 2^j) ≤ ENNReal.ofReal (S / 8^j) := by
  obtain ⟨Q,hQ,hser⟩ := Cell.IncrementSupply.series_bound hc (sub_pos.mpr hom)
    (show 1-η < 1-om by linarith) C (zero_le_one.trans hD)
  refine ⟨J*C*Q, by positivity, fun F hF j => ?_⟩
  have h₁ : 1 ≤ D * 2^j := one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ (by norm_num))
  refine (mul_le_mul_right (hF _ h₁) _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [le_div_iff₀ (by positivity)]
  have he := mul_le_mul_of_nonneg_left (hser j) (show 0 ≤ J*C by positivity)
  rw [Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),Real.rpow_natCast] at he
  exact le_trans (le_of_eq (by ring)) he

end TetrominoDeposition.Sh.Lower
