/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.PieceCostProduct

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {a s l e E h t w x y X Z p r q D A F : ℝ} {P : TailParameters}

lemma piece_power_sum (P : TailParameters) :
    ((1:ℝ)/2-P.δ)+(-P.τ/4) = piecePower P + 1/4 := by
  unfold piecePower
  ring

lemma price_multiplier (hp : P.τ+P.ε ≤ 1) (he : 0 < e) (hE : 0 ≤ E) :
    (513*(1+E/e))^(P.τ+P.ε) ≤ 513*(1+E/e)^(P.τ+P.ε) := by
  have hq := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 513) hp
  rw [Real.rpow_one] at hq
  rw [Real.mul_rpow (by norm_num) (by positivity)]
  exact mul_le_mul_of_nonneg_right hq (by positivity)

lemma piece_expense (hP : P.Valid) (hp : P.τ+P.ε ≤ 1)
    (hw : |w| < a) (hy : |y| < a)
    (hl : 0 < l) (hs : l ≤ s) (he : 0 < e) (hE : 0 ≤ E)
    (hn : edgeDist a w*pieceTolerance s e l ≤ 285*edgeDist a y*(E+e))
    (hd : width v a (share*l) y (share*pieceTolerance s e l) ≤ 513*(1+E/e)*width v a s w e) :
    let h := pieceTolerance s e l
    envelope P v a y (share*l) (share*h)/(share*h) ≤
      pieceBound P v a w s e E*(l/s)^(piecePower P) := by
  intro h
  have ht := hl.trans_le hs
  have hx := div_pos hl ht
  have hz := envelope_nonneg hP hw ht v e
  rw [div_le_iff₀ (mul_pos share_pos (tolerance_pos he hl ht))]
  refine (piece_product hP hw hy hl hs he hE hn hd).trans ?_
  rw [piece_power_sum, Real.rpow_add hx]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (price_multiplier hp he hE) (by positivity)) hz) ?_
  unfold pieceTolerance pieceBound share
  exact le_of_eq (by field_simp;ring)

end Chord

end TetrominoDeposition.Cell
