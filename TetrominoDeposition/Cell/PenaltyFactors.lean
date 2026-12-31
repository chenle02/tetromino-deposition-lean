/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ShortDuration

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {a s l e E h t w x y X Z p r q D A F : ℝ} {P : TailParameters}

lemma edge_factor (hP : P.Valid) (hw : |w| < a) (hy : |y| < a) (he : 0 < e) (hE : 0 ≤ E)
    (ht : 0 < t)
    (hn : edgeDist a w*(e*t^((1:ℝ)/4)) ≤ 285*edgeDist a y*(E+e)) :
    (edgeDist a y)^(-P.τ) ≤ (513*(1+E/e))^P.τ*t^(-P.τ/4)*(edgeDist a w)^(-P.τ) := by
  have hx := edge_pos hw
  have hz := edge_pos hy
  have hd := edge_test_gain hw hy he hE ht hn
  have hf := zero_lt_one.trans_le (loss_multiplier he hE)
  have hu := Real.rpow_le_rpow (by positivity) hd hP.hτ.le
  rw [Real.mul_rpow (by positivity) (by positivity),Real.mul_rpow hf.le (by positivity),
    Real.inv_rpow hx.le,Real.inv_rpow hz.le,Real.inv_rpow (by positivity),
    ← Real.rpow_mul ht.le] at hu
  rw [Real.rpow_neg hz.le,Real.rpow_neg hx.le,
    show -P.τ/4 = -((1:ℝ)/4*P.τ) by ring,Real.rpow_neg ht.le]
  exact hu

lemma width_factor (hP : P.Valid) (he : 0 < e) (hE : 0 ≤ E)
    (hd : width v a (share*l) y (share*h) ≤ 513*(1+E/e)*width v a s w e) :
    (lifted v a y (share*l) (share*h))^P.ε ≤
    (513*(1+E/e))^P.ε*(lifted v a w s e)^P.ε := by
  have hf := loss_multiplier he hE
  have hp := lifted_one v a w s e
  rw [← Real.mul_rpow (zero_le_one.trans hf) (zero_le_one.trans hp)]
  exact Real.rpow_le_rpow (zero_le_one.trans (lifted_one _ _ _ _ _))
    (max_le (one_le_mul_of_one_le_of_one_le hf hp)
      (hd.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (zero_le_one.trans hf))))
    hP.hε.le

end Chord

end TetrominoDeposition.Cell
