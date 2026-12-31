/-
Le Chen. Pay for the finite list of queries by increasing the length threshold. Book, Chapter
15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionFailure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

/-- The tenth term of the exponential series pays for L^5 when r² ≥ L. -/
def polyCost (a : ℝ) : ℝ := (Nat.factorial 10 : ℝ) / (a / 2)^10

lemma polynomial {a r L : ℝ} (ha : 0 < a) (hr : 0 ≤ r) (hl : 0 ≤ L)
    (hle : L ≤ r ^ 2) :
    L ^ 5 * Real.exp (-(a * r)) ≤ polyCost a * Real.exp (-(a / 2 * r)) := by
  have h₁ : L ^ 5 ≤ r ^ 10 :=
    (pow_le_pow_left₀ hl hle 5).trans_eq (by ring)
  have h₂ : r ^ 10 ≤ polyCost a * Real.exp (a / 2 * r) := by
    have e := Real.pow_div_factorial_le_exp (a / 2 * r) (by positivity) 10
    rw [mul_pow, div_le_iff₀ (by positivity)] at e
    rw [polyCost, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    exact (mul_comm _ _).trans_le (e.trans_eq (mul_comm _ _))
  refine (mul_le_mul_of_nonneg_right (h₁.trans h₂) (Real.exp_pos _).le).trans_eq ?_
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

namespace Decay

variable {α : unitInterval} {C ε L : ℝ} (H : Decay)

/-- Use twice the intermediate exponent for both the cutoff and the
final probability. -/
def finalPower : ℝ := H.power + H.power

lemma final_pos : 0 < H.finalPower := add_pos H.power_pos H.power_pos

lemma power_le (he : 0 < ε) (he1 : ε ≤ 1) (hL : 0 ≤ L) : ε ^ H.finalPower * L ≤ ε * L := by
  have h : ε ^ H.finalPower ≤ ε := by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge he he1
      (show 1 ≤ H.finalPower by unfold finalPower power; linarith [H.hd])
  exact mul_le_mul_of_nonneg_right h hL

lemma cutoff (he : 0 < ε) (h : C * ε ^ (-H.finalPower) ≤ L) :
    C ≤ ε ^ H.finalPower * L := by
  rw [Real.rpow_neg he.le, ← div_eq_mul_inv, div_le_iff₀ (Real.rpow_pos_of_pos he _)] at h
  exact h.trans_eq (mul_comm _ _)

lemma toll_sq (he : 0 < ε) (hL : 0 ≤ L) (h : 1 ≤ ε ^ H.finalPower * L) :
    L ≤ H.toll ε L ^ 2 := by
  rw [finalPower, Real.rpow_add he] at h
  unfold toll
  linarith only [mul_le_mul_of_nonneg_right h hL]

lemma exponent_le (S : Scale α) :
    S.ε ^ H.finalPower * S.L ≤ H.toll S.ε S.L := by
  have e : H.power ≤ H.finalPower := le_add_of_nonneg_right H.power_pos.le
  exact mul_le_mul_of_nonneg_right
    (Real.rpow_le_rpow_of_exponent_ge S.he S.he1 e) S.L.coe_nonneg

end Decay

end TetrominoDeposition.Cell.PowerConnection
