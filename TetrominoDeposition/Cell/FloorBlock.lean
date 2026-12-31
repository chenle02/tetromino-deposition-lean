/-
Le Chen. Concatenation and the lower speed estimate on the integer line. Book, Chapter 4.
-/module

public import TetrominoDeposition.Cell.BlockTarget
public import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {a b d : ℝ} {T t : Time}

def wholeBlocks (t T : Time) := ⌊(t : ℝ) / (T : ℝ)⌋₊

lemma floor_fits (t : Time) (hT : 0 < T) :
    (wholeBlocks t T : Time) * T ≤ t := by
  have hp : (0 : ℝ) < T := hT
  rw [← NNReal.coe_le_coe,NNReal.coe_mul,NNReal.coe_natCast]
  exact (le_div_iff₀ hp).mp (Nat.floor_le (div_nonneg t.coe_nonneg hp.le))

lemma floor_leftover (t : Time) (hT : 0 < T) :
    (t : ℝ) ≤ ((wholeBlocks t T : ℝ)+1)*T :=
  ((div_lt_iff₀ (show 0 < (T : ℝ) from hT)).mp (Nat.lt_floor_add_one _)).le

lemma floor_threshold (hT : 0 < T) (ha : 0 ≤ a) (hb : b < a)
    (ht : a * T / (a-b) ≤ (t : ℝ)) :
    b * (t : ℝ) ≤ (wholeBlocks t T : ℝ)*(a*T) := by
  have e := (div_le_iff₀ (sub_pos.mpr hb)).mp ht
  have g := mul_le_mul_of_nonneg_left (floor_leftover t hT) ha
  linarith

lemma floor_decay (t : Time) (hT : 0 < T) (hd : 0 ≤ d) :
    Real.exp (-d * (wholeBlocks t T : ℝ)) ≤
      Real.exp d * Real.exp (-(d / T) * (t : ℝ)) := by
  rw [← Real.exp_add,Real.exp_le_exp,neg_mul,neg_mul,div_mul_eq_mul_div]
  have g := mul_le_mul_of_nonneg_left (floor_leftover t hT) hd
  rw [← sub_eq_add_neg,le_sub_comm,div_le_iff₀ (show 0 < (T : ℝ) from hT)]
  linarith

end TetrominoDeposition.Cell
