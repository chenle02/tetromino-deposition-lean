/-
Le Chen. Cost of retained strip visits on the common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCostTarget
public import TetrominoDeposition.Cell.StripHitsMeans

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord StripHits

namespace StripCost

lemma young (x y : ℝ) : x*y ≤ x^2 + y^2 := by
  nlinarith [sq_nonneg (x-y)]

lemma marked (A B x : ℝ) :
    A^16*B^3 * |x| ≤ B^4 + A^32*B^2 * x^2 := by
  convert young (B^2) (A^16*B*|x|) using 1
  · ring
  · rw [mul_pow _ |x|, sq_abs]
    ring

lemma small {A S x : ℝ} (ha : 1 ≤ A) (hs : 0 < S)
    (h : |x| ≤ A^(-(20:ℝ))*S) :
    let B := A^2*S
    A^16*B^3 * |x| ≤ B^4 := by
  intro B
  have hA : 0 < A := by linarith
  have hb : 0 < B := by unfold B; positivity
  have hp : A^16 * A^(-(20:ℝ)) ≤ A^2 := by
    rw [← Real.rpow_natCast A 16, ← Real.rpow_add hA, ← Real.rpow_natCast A 2]
    exact Real.rpow_le_rpow_of_exponent_le ha (by norm_num)
  have hx : A^16 * |x| ≤ B :=
    (mul_le_mul_of_nonneg_left h (by positivity)).trans (by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right hp hs.le)
  calc
    _ = B^3 * (A^16 * |x|) := by ring
    _ ≤ B^3 * B := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = B^4 := by ring

end StripCost

end TetrominoDeposition.Cell
