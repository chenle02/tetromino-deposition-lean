/-
Le Chen. Freezing the curvature at the start of the block. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.StepSizes
public import TetrominoDeposition.Gaussian.SoftTaylor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

lemma step_drift {τ A h : ℝ} (ht : 0 < τ) (ha : 0 < A) (htu : τ ≤ 1)
    (hh : 0 < h) (hr : Real.sqrt h ≤ τ^3) {u v y z c L : ℝ}
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hy : |y| ≤ u * Real.sqrt h) (hz : |z| ≤ v * τ^3)
    (hl : |share τ A (z+c) * y - L| ≤ |y| * (h/τ)) :
    |soft τ A (z+c+y) - soft τ A (z+c) - bend τ A c*y^2/2 - L| ≤
      3 * (1 + u^4 + v^4) * (h*τ) := by
  have hk := bend_lip ht ha (z+c) c
  rw [add_sub_cancel_right] at hk
  have hk' : |(bend τ A (z+c) - bend τ A c) * y^2 / 2| ≤ |z| / τ^2 * y^2 / 2 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,abs_of_nonneg (sq_nonneg y)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hk (sq_nonneg _)) (by norm_num)
  have hs := soft_taylor ht ha (z+c) y
  refine le_trans ?_ (step_sizes ht htu hh hr hu hv hy hz)
  refine abs_le.mpr ⟨?_,?_⟩
  · linarith only [(abs_le.mp hk').1,(abs_le.mp hl).1,(abs_le.mp hs).1]
  · linarith only [(abs_le.mp hk').2,(abs_le.mp hl).2,(abs_le.mp hs).2]

end TetrominoDeposition.Gaussian
