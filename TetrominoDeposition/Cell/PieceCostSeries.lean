/-
Le Chen. Numerical scale comparisons and the cost of tracking a displacement. Book, Chapter
14. Physical units.
-/
module

public import TetrominoDeposition.Cell.PieceCostScale

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

variable {v : ℝ → ℝ} {a s l e E h t w x y X Z p r q D A F : ℝ} {P : TailParameters}

lemma sum_remainders (n : ℕ) :
    (∑ i ∈ Finset.range n, (1-share)^i) ≤ 1000 := by
  have he := geom_sum_mul (1-share) n
  have hh := pow_nonneg rest_pos.le n
  unfold share at *
  linarith

lemma piece_series (hd : 0 ≤ D) (hp : 1/8 ≤ piecePower P)
    (hq : 8 ≤ q) (n : ℕ) :
    (∑ i ∈ Finset.range n, 4*(D*((1-share)^i)^(piecePower P))^q) ≤ 4000*D^q := by
  have hu : 1 ≤ piecePower P*q := by nlinarith
  have hf := Real.rpow_nonneg hd q
  calc
    _ ≤ ∑ i ∈ Finset.range n, (4*D^q)*(1-share)^i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hi := pow_pos rest_pos i
      have hj := pow_le_one₀ rest_pos.le (sub_le_self (1:ℝ) share_pos.le) (n:=i)
      have ht := Real.rpow_le_rpow_of_exponent_ge hi hj hu
      rw [Real.rpow_one] at ht
      rw [Real.mul_rpow hd (by positivity),← Real.rpow_mul hi.le,← mul_assoc]
      exact mul_le_mul_of_nonneg_left ht (by positivity)
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      linarith only [mul_le_mul_of_nonneg_left (sum_remainders n) hf]

end Chord

end TetrominoDeposition.Cell
