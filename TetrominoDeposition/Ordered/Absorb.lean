module

public import TetrominoDeposition.Ordered.FamilyTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped Classical

namespace TetrominoDeposition.Ordered

variable {n r a β γ K B : ℝ} {b : ℕ}

/-- Strict exponent margin absorbs any fixed coefficient. -/
lemma absorb_power {u v : ℝ} (K : ℝ) (h : u < v) :
    ∀ᶠ n : ℝ in atTop, K * n ^ u ≤ n ^ v := by
  filter_upwards [eventually_gt_atTop 0,
    (tendsto_rpow_atTop (sub_pos.mpr h)).eventually (eventually_ge_atTop K)] with n hn hp
  calc
    K * n ^ u ≤ n ^ (v-u) * n ^ u := mul_le_mul_of_nonneg_right hp (Real.rpow_nonneg hn.le _)
    _ = n ^ v := by rw [← Real.rpow_add hn, sub_add_cancel]

lemma absorb_log (B : ℝ) (hk : 0 < K) :
    ∀ᶠ n : ℝ in atTop, K * Real.log n ^ B ≤ n := by
  have hp := (isLittleO_log_rpow_rpow_atTop B (show (0:ℝ) < 1 by norm_num)).bound
    (one_div_pos.mpr hk)
  filter_upwards [eventually_ge_atTop 1, hp] with n hn h
  have hn' := zero_le_one.trans hn
  simp only [Real.norm_eq_abs, Real.rpow_one, abs_of_nonneg hn',
    abs_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hn) B)] at h
  rw [one_div, le_inv_mul_iff₀ hk] at h
  exact h

def lossPower (a : ℝ) := min 1 (a/2)

lemma loss_margin (ha : 0 < a) :
    0 < lossPower a ∧ lossPower a ≤ 1 ∧ lossPower a < a :=
  ⟨lt_min one_pos (half_pos ha), min_le_left _ _, (min_le_right _ _).trans_lt (half_lt_self ha)⟩

lemma envelopes (ha : 0 < a) (hg : 0 < γ) (hk : 0 < K) (B : ℝ) :
    ∀ᶠ n : ℝ in atTop,
      K * n ^ (-20:ℝ) ≤ n ^ (-19:ℝ) ∧
      K * n ^ (11/2:ℝ) ≤ n ^ (6:ℕ) ∧
      K * Real.log n ^ B ≤ n ∧
      K * n ^ (γ/2) ≤ n ^ γ ∧
      K * n ^ (-a) ≤ n ^ (-lossPower a) := by
  filter_upwards [absorb_power K (show (-20:ℝ) < -19 by norm_num),
    absorb_power K (show (11/2:ℝ) < (6:ℕ) by norm_num), absorb_log B hk,
    absorb_power K (half_lt_self hg), absorb_power K (neg_lt_neg (loss_margin ha).2.2)]
    with n h₁ h₂ h₃ h₄ h₅
  rw [Real.rpow_natCast] at h₂
  exact ⟨h₁,h₂,h₃,h₄,h₅⟩

end TetrominoDeposition.Ordered
