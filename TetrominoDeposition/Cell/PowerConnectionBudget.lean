/-
Le Chen. Parameter choice before the translation and the clock space. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.PowerConnectionAbsorb

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell.PowerConnection

open Graphical SpatialTest

namespace Decay

variable {α : unitInterval} {v : ℝ} (H : Decay)

/-- A single upper constant for confinement, cutoff and probability. -/
def upper (α : unitInterval) (v : ℝ) : ℝ :=
  max 300 (max (4 * (1 + v)) (225 * (H.K + 15) * polyCost (H.coef α v)))

/-- A single lower constant for the width restriction and probability. -/
def lower (α : unitInterval) (v : ℝ) : ℝ :=
  min (factor α v / 4) (H.coef α v / 2)

lemma upper_ge : 300 ≤ H.upper α v := le_max_left _ _

lemma upper_one : 1 ≤ H.upper α v :=
  (show (1 : ℝ) ≤ 300 by norm_num).trans H.upper_ge

lemma lower_pos (ha : 0 < (α : ℝ)) (hv : 0 ≤ v) : 0 < H.lower α v :=
  lt_min (div_pos (factor_pos ha hv) (by norm_num)) (half_pos (H.coef_pos ha hv))

lemma scale_size {ε : ℝ} {L : Time} (he : 0 < ε) (he1 : ε ≤ 1)
    (h : H.upper α v * ε ^ (-H.finalPower) ≤ (L : ℝ)) : 4 * (1 + v) ≤ ε * L :=
  ((le_max_left _ _).trans (le_max_right _ _)).trans
    ((H.cutoff he h).trans (H.power_le he he1 L.coe_nonneg))

lemma scale_width {ε W : ℝ} {L : Time}
    (h : W ≤ H.lower α v * ε ^ 2 * L) : W ≤ factor α v / 4 * ε ^ 2 * L :=
  h.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg ε)) L.coe_nonneg)

lemma pay (S : Scale α) (hl : H.upper α S.v * S.ε ^ (-H.finalPower) ≤ (S.L : ℝ)) :
    225 * (H.K + 15) * (S.L : ℝ)^5 * tail H S ≤
      H.upper α S.v * Real.exp (-(H.lower α S.v * S.ε ^ H.finalPower * S.L)) := by
  have ha := H.coef_pos S.ha S.hv
  have hk := H.hK
  have hc := H.upper_one.trans (H.cutoff S.he hl)
  have hcost := polynomial ha (H.toll_pos S).le S.L.coe_nonneg
    (H.toll_sq S.he S.L.coe_nonneg hc)
  have he : H.lower α S.v * S.ε ^ H.finalPower * S.L ≤
      H.coef α S.v / 2 * H.toll S.ε S.L := by
    rw [mul_assoc]
    exact mul_le_mul (min_le_right _ _) (H.exponent_le S)
      (mul_nonneg (Real.rpow_pos_of_pos S.he _).le S.L.coe_nonneg) (half_pos ha).le
  have hc' : 225 * (H.K + 15) * polyCost (H.coef α S.v) ≤ H.upper α S.v :=
    (le_max_right _ _).trans (le_max_right _ _)
  rw [mul_assoc (225 * (H.K + 15))]
  refine (mul_le_mul_of_nonneg_left hcost (by positivity : 0 ≤ 225 * (H.K + 15))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul hc' (Real.exp_le_exp.mpr (neg_le_neg he))
    (Real.exp_pos _).le (zero_le_one.trans H.upper_one)

end Decay

end TetrominoDeposition.Cell.PowerConnection
