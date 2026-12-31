/-
Le Chen. The last tracking phase and the connection to a prescribed site. Book, Chapter 14.
Physical units, fixed positive fraction.
-/
module

public import TetrominoDeposition.Cell.ThousandthPowers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped ENNReal Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} {H : TailParameters}
  {n : Counts} {b : ℝ} {t u l s d : Time} {x y z : ℤ}
  {v : ℝ → ℝ} {a w h X p e E c D q r V g θ T ξ B C : ℝ}

lemma link_slack {j : ℕ} (ht : 1 ≤ T) (hj : (j:ℝ) ≤ 2*tp T 5)
    (hg : 48*tp T (-1) ≤ g) : (j:ℝ)*(24*tp T (-6)) ≤ g := by
  refine (mul_le_mul_of_nonneg_right hj (mul_nonneg (by norm_num : (0:ℝ) ≤ 24)
    (tp_pos ht (-6)).le)).trans ?_
  rw [mul_mul_mul_comm,tp_mul ht]
  norm_num
  exact hg

lemma link_loss {j : ℕ} (ht : 1 ≤ T) (hj : (j:ℝ) ≤ 2*tp T 5)
    (hh : 4*tp T 416 ≤ tp T 430) (hc : 2*C*tp T 420 ≤ tp T 430) :
    (j:ℝ)*tp T 411 + tp T 420*C ≤ tp T 430 := by
  have he := mul_le_mul_of_nonneg_right hj (tp_pos ht 411).le
  rw [mul_assoc,tp_mul ht] at he
  norm_num at he
  linarith only [hh,hc,he]

lemma link_total {j : ℕ} (ht : 1 ≤ T) (hj : (j:ℝ) ≤ 2*tp T 5)
    (hq : 8 ≤ q) (he : 11*tp T 5 ≤ tp T 1000) :
    (4*(j:ℝ)+3)*T^(-20*q) ≤ T^(-10*q) := by
  have hm : 4*(j:ℝ)+3 ≤ T^(10*q) :=
    calc
      _ ≤ 11*tp T 5 := by linarith only [hj,one_le_tp ht (by norm_num : (0:ℝ) ≤ 5)]
      _ ≤ tp T 1000 := he
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le ht (by linarith)
  refine (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ T^(-20*q))).trans_eq ?_
  rw [← Real.rpow_add (zero_lt_one.trans_le ht)]
  congr 1
  ring

end Chord

end TetrominoDeposition.Cell
