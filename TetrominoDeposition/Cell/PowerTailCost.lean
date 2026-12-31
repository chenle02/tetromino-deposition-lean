/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.RegularizedTime

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {v : ℝ → ℝ} {a w x y s r δ τ q C K D R : ℝ} {t : Time}

lemma exp_tail_cost (hq : 0 < q) (hy : 1 ≤ y) :
    2 * Real.exp (-((q+1)*y)) ≤ (y⁻¹)^q := by
  have hp := zero_lt_one.trans_le hy
  have hl : (2:ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  rw [Real.rpow_def_of_pos (by positivity),Real.log_inv,hl,← Real.exp_add,Real.exp_le_exp]
  linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2),
    mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hp) hq.le]

lemma tail_minimum (hs : 1 ≤ s) (hR : 1 ≤ R) (hR' : s ≤ R^2)
    (hr : 2*R ≤ r) : r/R ≤ min (r^2/(1+s)) r := by
  have hp : 0 < r := by linarith
  have hl := zero_lt_one.trans_le hR
  refine le_min ?_ (div_le_self hp.le hR)
  rw [div_le_div_iff₀ hl (by linarith)]
  have hh : 1+s ≤ r*R := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left hh hp.le]

lemma exp_tail_power (hq : 0 < q) (hD : 1 ≤ D)
    (hs : 1 ≤ s) (hR : 1 ≤ R) (hR' : s ≤ R^2)
    (hC : 8*D^2*(q+1) ≤ C) (hx : C*R < x) :
    2 * Real.exp (-(min ((x/2)^2 / (1+s)) (x/2)) / (4*D^2)) ≤ (C*R/x)^q := by
  have hd := zero_lt_one.trans_le hD
  have hl := zero_lt_one.trans_le hR
  have hc : 2*4 ≤ C := by nlinarith [mul_nonneg (sq_nonneg D) hq.le]
  have hcp : 0 < C := by linarith
  have hy : 1 ≤ x/(C*R) := (one_le_div (by positivity)).mpr hx.le
  have hr : 2*R ≤ x/2 := by nlinarith
  have hb := exp_tail_cost hq hy
  rw [inv_div] at hb
  refine le_trans ?_ hb
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rw [Real.exp_le_exp,neg_div,neg_le_neg_iff,le_div_iff₀ (by positivity)]
  refine le_trans ?_ (tail_minimum hs hR hR' hr)
  have hx' := (mul_pos hcp hl).trans hx
  field_simp
  nlinarith [mul_le_mul_of_nonneg_right hC hx'.le]

end Chord

end TetrominoDeposition.Cell
