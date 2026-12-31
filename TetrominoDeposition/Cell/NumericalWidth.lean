/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.NumericalHeight

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma numerical_width (hP : P.Valid) (hd : P.δ ≤ 1/10000) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (ht : 1 ≤ T) (hu : Relevant P v a w T r)
    (hR : 2 ≤ R) (hb : R ≤ T^((1:ℝ)/2000)) (hs : s ∈ Icc (T/R) (2*T))
    (hw : T^(-(1:ℝ)/2000) ≤ edgeDist a w) :
    let S := heightScale P v a w s r
    let W := widthScale P v a w s r
    S/a ≤ W ∧ W ≤ (4*|leftRate v a|+2)*T := by
  intro S W
  have hp := zero_lt_one.trans_le ht
  have ht' := window_time ht hR hb hs
  have hq := zero_lt_one.trans_le ht'
  have h₁ : 0 < S := zero_lt_one.trans_le (scale_solution hP hv he hu.1 ht' hu.2.2.1).1
  have h₂ := (numerical_height hP hd hv he ht hu hR hb hs).2
  have h₃ : S/edgeDist a w ≤ T := by
    rw [div_le_iff₀ (edge_pos hu.1)]
    refine h₂.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hw hp.le))
    simpa only [Real.rpow_add hp,Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_le ht
        (show (502:ℝ)/1000 ≤ 1 + -(1:ℝ)/2000 by norm_num))
  have h₄ : leftRate v a*s ≤ |leftRate v a| *(2*T) :=
    mul_le_mul (le_abs_self _) hs.2 hq.le (abs_nonneg _)
  refine ⟨width_lower hv he hu.1 hq h₁,(width_upper hv he hu.1 hq h₁).trans ?_⟩
  rw [mul_div_assoc]
  linarith only [h₃,h₄]

end Chord

end TetrominoDeposition.Cell
