/-
Le Chen. An explicit bound for the difference of two normalized increments from their midpoint
defect. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.GapJensenDef
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

lemma gap_root_nonneg (x : ℝ) : 0 ≤ gapRoot x := Real.sqrt_nonneg _

lemma gap_root_sq (x : ℝ) : gapRoot x ^ 2 = 1+x^2 :=
  Real.sq_sqrt (by positivity)

lemma gap_root_le (x : ℝ) : gapRoot x ≤ 1+|x| := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [gap_root_sq]
  linarith only [abs_nonneg x,sq_abs x]

lemma gap_average_nonneg (x y : ℝ) : 0 ≤ gapAverage x y :=
  div_nonneg (add_nonneg (gap_root_nonneg _) (gap_root_nonneg _)) zero_le_two

private lemma gap_product (x y : ℝ) :
    (gapRoot x*gapRoot y)^2 - (1+x*y)^2 = (x-y)^2 := by
  rw [mul_pow,gap_root_sq,gap_root_sq]
  ring

private lemma gap_product_le (x y : ℝ) : 1+x*y ≤ gapRoot x*gapRoot y :=
  le_of_sq_le_sq (sub_nonneg.mp ((gap_product x y).ge.trans' (sq_nonneg _)))
    (mul_nonneg (gap_root_nonneg _) (gap_root_nonneg _))

private lemma gap_squares (x y : ℝ) :
    2*(gapAverage x y ^ 2 - gapRoot ((x+y)/2) ^ 2) =
      gapRoot x*gapRoot y - (1+x*y) := by
  rw [gap_root_sq]
  unfold gapAverage
  linarith only [gap_root_sq x,gap_root_sq y]

lemma gap_midpoint (x y : ℝ) : gapRoot ((x+y)/2) ≤ gapAverage x y := by
  refine le_of_sq_le_sq ?_ (gap_average_nonneg x y)
  linarith only [gap_squares x y,gap_product_le x y]

lemma gap_defect_nonneg (x y : ℝ) : 0 ≤ gapDefect x y :=
  sub_nonneg.mpr (gap_midpoint x y)

/-- On the event where the average cost is bounded by L, the Jensen
defect controls the square of the difference with a uniform coefficient. -/
lemma gap_defect_controls {x y L : ℝ} (h : gapAverage x y ≤ L) :
    (x-y)^2 ≤ 8*L^3*gapDefect x y := by

  have hp : gapRoot x*gapRoot y ≤ L^2 := by
    refine le_trans ?_ (pow_le_pow_left₀ (gap_average_nonneg x y) h 2)
    unfold gapAverage
    linarith only [sq_nonneg (gapRoot x-gapRoot y)]
  have hu : gapRoot x*gapRoot y + (1+x*y) ≤ 2*L^2 :=
    (add_le_add hp ((gap_product_le x y).trans hp)).trans_eq (two_mul _).symm
  have hv : gapAverage x y + gapRoot ((x+y)/2) ≤ 2*L :=
    (add_le_add h ((gap_midpoint x y).trans h)).trans_eq (two_mul _).symm
  have he : gapRoot x*gapRoot y - (1+x*y) ≤ 2*(gapDefect x y * (2*L)) := by
    rw [← gap_squares,sq_sub_sq,mul_comm (_+_) (_-_)]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hv (gap_defect_nonneg x y)) zero_le_two
  rw [← gap_product,sq_sub_sq,mul_comm (_+_) (_-_)]
  refine (mul_le_mul_of_nonneg_left hu (sub_nonneg.mpr (gap_product_le x y))).trans
    ((mul_le_mul_of_nonneg_right he (by positivity : 0 ≤ 2*L^2)).trans_eq ?_)
  ring

end TetrominoDeposition.Ages.Diagram
