/-
Le Chen. Cost of retained strip visits on the common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCostWeights

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord StripHits

namespace StripCost

variable {A C : ℝ}

lemma gain (ha : 1 ≤ A) : A^64 * A^(-(65:ℝ)) ≤ A := by
  have hA : 0 < A := by linarith
  rw [← Real.rpow_natCast A 64, ← Real.rpow_add hA]
  simpa only [Real.rpow_one] using
    (Real.rpow_le_rpow_of_exponent_le ha (show (64:ℕ) + (-(65:ℝ)) ≤ (1:ℝ) by norm_num))

lemma coefficient (ha : 1 ≤ A) (hc : 1 ≤ C) :
    C^2*A + (C^2+2*C)*(A^64*A^(-(65:ℝ))) + 96*C ≤ 100*C^2*A := by
  have hC : 0 < C := by linarith
  have hA : 0 < A := by linarith
  have h₁ : C ≤ C^2 := by nlinarith
  have h₂ : C ≤ C^2*A := h₁.trans (le_mul_of_one_le_right (sq_nonneg _) ha)
  calc
    _ ≤ C^2*A + (3*C^2)*A + 96*(C^2*A) := by
      gcongr
      · linarith
      · exact gain ha
    _ = _ := by ring

lemma margin (ha : 1 ≤ A) : A^5 ≤ A^16 * A^(-(10:ℝ)) := by
  have hA : 0 < A := by linarith
  rw [← Real.rpow_natCast A 5, ← Real.rpow_natCast A 16, ← Real.rpow_add hA]
  exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)

end StripCost

end TetrominoDeposition.Cell
