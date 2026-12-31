/-
Le Chen. Expected maximum length of a marked strip list. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMaximumTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripMaximum

variable {A H R C m n L K : ℝ}

lemma list_ratio (ha : 1 ≤ A) (hc : 1 ≤ C) (he : 4*Real.exp 2*(2*C+1) ≤ A)
    (hn : 0 < n) (hl : L ≤ C*n*A^100) (hm : n*A^(-(65:ℝ)) ≤ m) (hm' : m ≤ n) :
    Real.exp 2 * n * (2*L+m) * (4*A^(-(256:ℝ))) / m^2 ≤ A⁻¹ := by
  have hp := zero_lt_one.trans_le ha
  have hc' := zero_lt_one.trans_le hc
  have hf : 2*L+m ≤ (2*C+1)*n*A^100 := by
    have hh : 1 ≤ A^100 := one_le_pow₀ ha
    linarith only [hl,hm',le_mul_of_one_le_right hn.le hh]
  have h₀ : 0 < n*A^(-(65:ℝ)) := by positivity
  have hm₀ := h₀.trans_le hm
  rw [div_le_iff₀ (by positivity : 0 < m^2)]
  calc
    _ ≤ Real.exp 2 * n * ((2*C+1)*n*A^100) * (4*A^(-(256:ℝ))) := by
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf (by positivity))
        (by positivity)
    _ = (4*Real.exp 2*(2*C+1)) * A^(-(26:ℝ)) * (n*A^(-(65:ℝ)))^2 := by
      simp only [Real.rpow_neg hp.le,Real.rpow_ofNat]
      field_simp
    _ ≤ A * A^(-(2:ℝ)) * m^2 := by
      have h := Real.rpow_le_rpow_of_exponent_le ha (by norm_num : -(26:ℝ) ≤ -2)
      exact mul_le_mul (mul_le_mul he h (by positivity) hp.le)
        (pow_le_pow_left₀ h₀.le hm 2) (by positivity) (by positivity)
    _ = _ := by rw [Real.rpow_neg hp.le,Real.rpow_two]; field_simp

end StripMaximum

end TetrominoDeposition.Cell
