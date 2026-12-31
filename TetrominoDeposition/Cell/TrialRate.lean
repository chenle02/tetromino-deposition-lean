/-
Le Chen. Connecting the origin to a short interval of columns on the line. Book, Chapters 1
and 4.
-/
module

public import TetrominoDeposition.Cell.WindowTarget
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

lemma trial_rate {p : ℝ} (hp : 0 < p) (hp' : p ≤ 1) :
    ∃ d : ℝ, 0 < d ∧ Real.exp (-d) = p * Real.exp (-1) + (1-p) := by
  let r := p * Real.exp (-1) + (1-p)
  have hr : 0 < r := add_pos_of_pos_of_nonneg (mul_pos hp (Real.exp_pos _)) (by linarith)
  have hr' : r < 1 := by
    have hh := mul_lt_mul_of_pos_left (Real.exp_lt_one_iff.mpr (show (-1:ℝ) < 0 by norm_num)) hp
    unfold r
    linarith
  exact ⟨-Real.log r,neg_pos.mpr (Real.log_neg hr hr'),by rw [neg_neg,Real.exp_log hr]⟩

lemma advance_cost {x y z : ℤ} (he : |z-y| + 1 = |x-y|) :
    |((z-y : ℤ) : ℝ)| = |((x-y : ℤ) : ℝ)| - 1 := by
  rw [eq_sub_iff_add_eq]
  exact_mod_cast he

lemma advance_decay {p d : ℝ} (hd : Real.exp (-d) = p * Real.exp (-1) + (1-p))
    {x y z : ℤ} (he : |z-y| + 1 = |x-y|) (m : ℕ) :
    p * Real.exp (|((z-y : ℤ) : ℝ)| - d*m) +
    (1-p) * Real.exp (|((x-y : ℤ) : ℝ)| - d*m) =
    Real.exp (|((x-y : ℤ) : ℝ)| - d*(m+1 : ℕ)) := by
  let r := |((x-y : ℤ) : ℝ)| - d*m
  rw [advance_cost he,show |((x-y : ℤ) : ℝ)| - 1 - d*m = -1+r by unfold r; ring,
    show |((x-y : ℤ) : ℝ)| - d*(m+1 : ℕ) = -d+r by unfold r; push_cast; ring,
    Real.exp_add,Real.exp_add,hd]
  unfold r
  ring

end TetrominoDeposition.Cell
