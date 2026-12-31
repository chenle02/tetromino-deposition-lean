/-
Le Chen. The cost of reaching other intervals and upper deviations on the line. Book, Chapter
4.
-/
module

public import TetrominoDeposition.Cell.UpperMultiple

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {t T : Time} {a b d : ℝ}

lemma next_fits (t : Time) (hT : 0 < T) :
    t ≤ ((wholeBlocks t T + 1 : ℕ) : Time)*T := by
  rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_natCast,Nat.cast_succ]
  exact floor_leftover t hT

lemma next_threshold (hT : 0 < T) (ha : 0 ≤ a) (hb : a < b)
    (ht : a * T / (b-a) ≤ (t : ℝ)) :
    ((wholeBlocks t T + 1 : ℕ) : ℝ)*(a*T) ≤ b*t := by
  have e := (div_le_iff₀ (sub_pos.mpr hb)).mp ht
  have g := floor_fits t hT
  rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_natCast] at g
  rw [Nat.cast_succ]
  linarith [mul_le_mul_of_nonneg_left g ha]

lemma next_decay (t : Time) (hT : 0 < T) (hd : 0 < d) :
    Real.exp (-d * ((wholeBlocks t T + 1 : ℕ) : ℝ)) ≤
      Real.exp (-(d / T) * (t : ℝ)) := by
  have h := mul_le_mul_of_nonneg_left (floor_leftover t hT) hd.le
  rw [Real.exp_le_exp,Nat.cast_succ,neg_mul,neg_mul,neg_le_neg_iff,div_mul_eq_mul_div,
    div_le_iff₀ (show 0 < (T : ℝ) from hT)]
  linarith

end TetrominoDeposition.Cell
