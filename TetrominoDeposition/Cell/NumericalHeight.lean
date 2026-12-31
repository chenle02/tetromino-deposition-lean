/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ScaleMonotonicity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma numerical_height (hP : P.Valid) (hd : P.δ ≤ 1/10000) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (ht : 1 ≤ T) (hu : Relevant P v a w T r)
    (hR : 2 ≤ R) (hb : R ≤ T^((1:ℝ)/2000)) (hs : s ∈ Icc (T/R) (2*T)) :
    T^((499:ℝ)/1000) ≤ heightScale P v a w s r ∧
    heightScale P v a w s r ≤ T^((502:ℝ)/1000) := by
  have hp := zero_lt_one.trans_le ht
  have ht' := window_time ht hR hb hs
  have hf := scale_floor hP hv he hu.1 ht hu.2.2.1
  have hh := relevant_height hP hd hv he ht hu
  have hx := zero_le_one.trans (scale_solution hP hv he hu.1 ht' hu.2.2.1).1
  have hc := coarse_window hP hv he hu.1 ht hu.2.2.1 hR hb hs
  constructor
  · apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hp ((1:ℝ)/2000))).mp
    rw [← Real.rpow_add hp]
    exact (Real.rpow_le_rpow_of_exponent_le ht (by linarith :
      (1:ℝ)/2000 + 499/1000 ≤ 1/2-P.δ)).trans
      (hf.trans (hc.1.trans (mul_le_mul_of_nonneg_right hb hx)))
  refine (hc.2.trans (mul_le_mul (hR.trans hb) hh
    (zero_le_one.trans (scale_solution hP hv he hu.1 ht hu.2.2.1).1) (by positivity))).trans ?_
  rw [← Real.rpow_add hp]
  exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)

end Chord

end TetrominoDeposition.Cell
