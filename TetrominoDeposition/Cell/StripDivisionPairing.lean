/-
Le Chen. Loss per omitted covariance. Book, Chapter 14 L:power-median.
-/
module

public import TetrominoDeposition.Cell.StripDivisionSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace StripDivision

lemma pairing_bound {C D R S B π f y z x : ℝ}
    (hc : 1 ≤ C) (hd : D ≤ C) (hr : 1 ≤ R) (hp : 0 ≤ π)
    (hb : 0 ≤ B) (hB : B ≤ 2*S)
    (hf : f ≤ R^(-(12000:ℝ))*π) (hy : 0 ≤ y)
    (he : x^2 ≤ y*z) (hz : z ≤ C*π*B^2)
    (hu : y ≤ 2*f*B^2 + D*R^(-(8000:ℝ))*S^2*π) :
    x ≤ omitted C R S π := by
  have h₁ : y ≤ (8+C)*R^(-(8000:ℝ))*S^2*π := by
    have h := Real.rpow_le_rpow_of_exponent_le hr (by norm_num : -(12000:ℝ) ≤ -8000)
    refine hu.trans ?_
    calc
      _ ≤ 2*(R^(-(8000:ℝ))*π)*(2*S)^2 + C*R^(-(8000:ℝ))*S^2*π := by
        have hf' := hf.trans (mul_le_mul_of_nonneg_right h hp)
        gcongr
      _ = _ := by ring
  have h₂ : z ≤ (8+C)*π*(2*S)^2 := by
    refine hz.trans ?_
    have : C ≤ 8+C := by linarith
    gcongr
  have heq : R^(-(8000:ℝ)) = (R^(-(4000:ℝ)))^2 := by
    rw [pow_two,← Real.rpow_add (by linarith : 0 < R)]
    norm_num
  apply le_of_sq_le_sq _ (by unfold omitted; positivity)
  refine (he.trans (mul_le_mul_of_nonneg_left h₂ hy)).trans ?_
  refine (mul_le_mul_of_nonneg_right h₁ (by positivity)).trans ?_
  rw [heq]
  unfold omitted
  exact le_of_eq (by ring)

end StripDivision

end TetrominoDeposition.Cell
