/-
Le Chen. Two intervals from convexity and one displacement step. Book, Chapter 14. Physical
units.
-/
module

public import TetrominoDeposition.Cell.LeftRate

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {v : ℝ → ℝ} {A B a u w x y z ω c h s t e d p k X Y : ℝ}

lemma initial_test (hv : ConvexOn ℝ univ v) (hmin : ∀ u, v 0 ≤ v u)
    (hA : 0 < A) (hz : 0 < z) (hω : 0 < ω) (hw : ω < 1)
    (ht : v z-v 0 ≤ A*(1-ω)*z) :
    leftRate v (ω*z/3) ≤ A*(1-2*ω/3) := by
  have ha : ω*z/3 < z := by nlinarith
  have hl := (hv.leftDeriv_le_rightDeriv_of_mem_interior (interior_all (ω*z/3))).trans
    (hv.rightDeriv_le_slope_of_mem_interior (interior_all (ω*z/3)) (mem_univ z) ha)
  refine hl.trans ?_
  rw [slope_def_field,div_le_iff₀ (sub_pos.mpr ha)]
  linarith [hmin (ω*z/3),show 0 ≤ A*ω^2*z by positivity]

lemma final_test (hv : ConvexOn ℝ univ v) (hmin : ∀ u, A*|u| ≤ v u)
    (hA : 0 < A) (hB : 0 < B) (hω : 0 < ω)
    (h : 2*v 0 < A*ω*B) (hx : B ≤ x) :
    A*(1-ω/2) < leftRate v x := by
  have hp := hB.trans_le hx
  have hl := hmin x
  rw [abs_of_pos hp] at hl
  have he := left_support hv x 0
  by_contra! hw
  linarith [mul_le_mul_of_nonneg_left hx (show 0 ≤ A*ω by positivity),
    mul_le_mul_of_nonneg_right hw hp.le]

end Chord

end TetrominoDeposition.Cell
