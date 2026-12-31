/-
Le Chen. Reach of one-cell paths on the line. Book, Chapters 13 and 14. Directions refer to
motion backwards from the output.
-/
module

public import TetrominoDeposition.Cell.OneDirection
public import TetrominoDeposition.Cell.SharpTilt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
  {n : Counts} {b : Bits} {s r t : Time} {x y z : ℤ} {k : ℕ}

lemma velocity_direction (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ)) (u : ℝ) :
    1 - (α:ℝ) + (α:ℝ) * u ≤ velocity P N (marks ∘ B) u := by
  have hm := (scoreGenerator α ha Ω P N B h u {0} _ (site_readout 0)).1
  have he := slope_duration (f':=fun x => -localGenerator α u {0} (fun G =>
    readMean P N B u G x) (fun f => f 0)) hm.1.neg
    (fun x hx => (hm.2 x hx).2.neg) (fun x _ => neg_le_neg (direction_rate h u x))
    (le_refl 0) (show (0:ℝ) ≤ 1 by norm_num)
  simp only [Pi.neg_apply,read_initial h,Pi.zero_apply,neg_zero,sub_zero,mul_one,
    neg_le_neg_iff] at he
  refine he.trans ?_
  unfold readMean scoreProfile
  rw [Real.toNNReal_one]
  simpa only [NNReal.coe_one,mul_one,velocity] using mean_below_speed (cell_inputs h) .output u 0 1

lemma tilt_floor (h : MarkedClocks α P N B) (ha : 0 < (α:ℝ)) (u : ℝ) :
    1 - (α:ℝ) + (α:ℝ) * |u| ≤ velocity P N (marks ∘ B) u := by
  rcases le_total 0 u with hl | hl
  · rw [abs_of_nonneg hl]
    exact velocity_direction h ha u
  · rw [abs_of_nonpos hl,←cell_even h u]
    exact velocity_direction h ha (-u)

end TetrominoDeposition.Cell
