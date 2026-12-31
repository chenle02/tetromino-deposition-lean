/-
Le Chen. Finite-time bias for one cell on the line. Book, Chapters 4 and 14.
-/
module

public import TetrominoDeposition.Cell.DoublingExp
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval} {M : Ω → Marks}
  {u U θ D : ℝ} {z : ℤ} {s t : Time}

lemma join_count_log {x : ℝ} (hx : 0 ≤ x) :
    Real.log (2*(96*Real.exp 1*x)+1) ≤ 11 * Real.log (2+x) := by
  have hp : 0 < 2+x := by linarith
  have he : (2:ℝ)^10 ≤ (2+x)^10 := by gcongr; linarith
  have h : 2*(96*Real.exp 1*x)+1 ≤ (2+x)^11 := by
    rw [pow_succ]
    exact le_trans (b:=(2:ℝ)^10*(2+x))
      (by linarith [mul_le_mul_of_nonneg_right Real.exp_one_lt_three.le hx])
      (mul_le_mul_of_nonneg_right he hp.le)
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_pow] at hh
  exact_mod_cast hh

lemma biasScale_pos (t : Time) : 0 < biasScale t :=
  Real.sqrt_pos_of_pos (mul_pos (by positivity)
    (Real.log_pos (by linarith [t.coe_nonneg])))

lemma biasScale_square (t : Time) :
    biasScale t ^ 2 = (1+(t:ℝ)) * Real.log (2+(t:ℝ)) := by
  have hp := Real.log_pos (by linarith [t.coe_nonneg] : 1 < 2+(t:ℝ))
  exact Real.sq_sqrt (by positivity)

lemma biasScale_le (t : Time) : biasScale t ≤ 1+(t:ℝ) := by
  have hl : Real.log (2+(t:ℝ)) ≤ 1+(t:ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (by positivity : 0 < 2+(t:ℝ))]
  nlinarith [t.coe_nonneg,biasScale_square t,
    mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 1+(t:ℝ))]

end TetrominoDeposition.Cell
