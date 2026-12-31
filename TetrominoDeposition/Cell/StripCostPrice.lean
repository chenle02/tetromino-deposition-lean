/-
Le Chen. Cost of retained strip visits on the common event. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripCostPowers

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Chord StripHits

namespace StripCost

variable {A S C π r X Y Z : ℝ}

lemma price (ha : 1 ≤ A) (hs : 0 < S) (hc : 1 ≤ C) (hp : 0 ≤ π) (hr : 0 ≤ r)
    (hv : Y ≤ C^2*π*A*r) (hh : Z ≤ (C^2+2*C)*π*r*A^(-(65:ℝ))) :
    let B := A^2*S
    B^4*Y + A^64*B^4*Z + r*(96*C*π*B^4) ≤ 100*C^2*A*B^4*π*r := by
  intro B
  have hA : 0 < A := by linarith
  calc
    _ ≤ B^4*(C^2*π*A*r) + A^64*B^4*((C^2+2*C)*π*r*A^(-(65:ℝ))) + r*(96*C*π*B^4) :=
      add_le_add (add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
        (mul_le_mul_of_nonneg_left hh (by positivity))) le_rfl
    _ = (C^2*A + (C^2+2*C)*(A^64*A^(-(65:ℝ))) + 96*C) * B^4 * π * r := by ring
    _ ≤ _ := by
      gcongr
      exact coefficient ha hc

lemma unscale (ha : 1 ≤ A) (hs : 0 < S) (hc : 1 ≤ C) (hp : 0 ≤ π) (hr : 0 ≤ r) :
    let B := A^2*S
    A^16*B^3*X ≤ 100*C^2*A*B^4*π*r →
    2*B*X ≤ 200*C^2*A^(-(10:ℝ))*S^2*π*r := by
  intro B h
  have hA : 0 < A := by linarith
  have hB : 0 < B := by unfold B; positivity
  apply le_of_mul_le_mul_left _ (show 0 < A^16*B^2 by positivity)
  calc
    _ = 2*(A^16*B^3*X) := by ring
    _ ≤ 2*(100*C^2*A*B^4*π*r) := by gcongr
    _ = A^5 * (200*C^2*B^2*S^2*π*r) := by unfold B; ring
    _ ≤ (A^16*A^(-(10:ℝ))) * (200*C^2*B^2*S^2*π*r) :=
      mul_le_mul_of_nonneg_right (margin ha) (by positivity)
    _ = _ := by ring

end StripCost

end TetrominoDeposition.Cell
