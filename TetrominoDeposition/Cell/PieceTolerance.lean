/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ScaleTrackingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {a s l e E h t w x y X Z p r q D A F : ℝ} {P : TailParameters}

lemma share_pos : 0 < share := by norm_num [share]
lemma share_lt : share < 1 := by norm_num [share]
lemma rest_pos : 0 < 1-share := sub_pos.mpr share_lt

lemma tolerance_pos (he : 0 < e) (hl : 0 < l) (hs : 0 < s) :
    0 < pieceTolerance s e l := by unfold pieceTolerance; positivity

lemma tolerance_le (he : 0 < e) (hl : 0 < l) (hs : l ≤ s) :
    pieceTolerance s e l ≤ e :=
  mul_le_of_le_one_right he.le (Real.rpow_le_one
    (div_pos hl (hl.trans_le hs)).le ((div_le_one (hl.trans_le hs)).mpr hs) (by norm_num))

lemma quarter_root : (1-share)^((1:ℝ)/4) ≤ 1-share/4 := by
  apply (Real.rpow_le_rpow_iff (Real.rpow_nonneg rest_pos.le _)
    (by norm_num [share]) (by norm_num : (0:ℝ) < 4)).mp
  rw [← Real.rpow_mul rest_pos.le,show (1:ℝ)/4*4 = 1 by norm_num,Real.rpow_one,
    show (4:ℝ) = ↑(4:ℕ) by norm_num,Real.rpow_natCast]
  norm_num [share]

lemma tolerance_next (he : 0 < e) (hl : 0 < l) (hs : 0 < s) :
    pieceTolerance s e ((1-share)*l) ≤ (1-share/4)*pieceTolerance s e l := by
  unfold pieceTolerance
  rw [mul_div_assoc,Real.mul_rpow rest_pos.le (div_pos hl hs).le,mul_left_comm]
  exact mul_le_mul_of_nonneg_right quarter_root (by positivity)

end Chord

end TetrominoDeposition.Cell
