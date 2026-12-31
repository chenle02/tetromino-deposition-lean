/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.ScaleFloor

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {H K ζ C a w s t x y r T R δ ε τ : ℝ} {P : TailParameters}

lemma relevant_distance (hP : P.Valid) (hv : ConvexOn ℝ univ v)
    (he : ∀ x, v (-x) = v x) (ht : 1 ≤ T) (hu : Relevant P v a w T r) :
    T^(-2*P.δ/P.τ) ≤ edgeDist a w := by
  have hd := edge_pos hu.1
  have hp := zero_lt_one.trans_le ht
  have hτ := hP.hτ
  have hb := (scale_baseline hP hv he hu.1 ht le_rfl).trans hu.2.1
  have hx : edgeDist a w ^ (-P.τ) ≤ T^(2*P.δ) := by
    apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hp ((1:ℝ)/2-P.δ))).mp
    rw [← Real.rpow_add hp,show (1:ℝ)/2-P.δ+2*P.δ = 1/2+P.δ by ring]
    exact hb
  apply (Real.rpow_le_rpow_iff_of_neg hd (Real.rpow_pos_of_pos hp (-2*P.δ/P.τ))
    (neg_lt_zero.mpr hτ)).mp
  rw [← Real.rpow_mul hp.le,show -2*P.δ/P.τ*(-P.τ) = 2*P.δ by field_simp]
  exact hx

end Chord

end TetrominoDeposition.Cell
