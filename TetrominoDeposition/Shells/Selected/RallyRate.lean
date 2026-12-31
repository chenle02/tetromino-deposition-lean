/-
Le Chen. Pay for the band oscillation at the enlarged tolerance. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.RallyOsc
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {T A B C K e : ℝ}

lemma rate (hT : 0 < T) (hb : 0 < B) (hc : 1 ≤ C) (hr : T^e*A ≤ B*K)
    {x : ℝ} (hx : B*x ≤ 8*C*A) : x ≤ 8*C*K*T^(-e) := by
  rw [Real.rpow_neg hT.le,← div_eq_mul_inv,le_div_iff₀ (Real.rpow_pos_of_pos hT _)]
  apply le_of_mul_le_mul_left _ hb
  have h := mul_le_mul_of_nonneg_left hr (zero_le_one.trans hc)
  linarith only [h,mul_le_mul_of_nonneg_left hx (Real.rpow_nonneg hT.le e)]

lemma rate_add {c D : ℝ} (hT : 1 ≤ T) (hD : 0 < D) (hc : 1 ≤ C) (hK : 1 ≤ K) :
    D*T^(-c) + 8*C*K*T^(-e) ≤ (D+8*C*K)*T^(-min c e) := by
  have hp : 0 ≤ 8*C*K := mul_nonneg
    (mul_nonneg (by norm_num) (zero_le_one.trans hc)) (zero_le_one.trans hK)
  rw [add_mul]
  exact add_le_add
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg (min_le_left c e))) hD.le)
    (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hT (neg_le_neg (min_le_right c e))) hp)

end Rally

end TetrominoDeposition.Shells.Selected
