/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.CenteredSquare
public import TetrominoDeposition.Cell.MedianLocation
public import TetrominoDeposition.Cell.EnvelopeTail

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

open Chord

theorem smallSetMoment : SmallSetMoment.{v} := by
  intro H hH v hv he a w s q ha hw hs hq Ω _ P _ X hx ht
  have h₁ := envelope_tail hH hv he ha hw hs hq ht (r:=1) le_rfl
  rw [Real.one_rpow] at h₁
  have hh := under_half hq h₁
  have hu := zero_lt_one.trans_le (scale_solution hH hv he hw hs (r:=1) le_rfl).1
  refine ⟨median_exists hx hh,?_⟩
  intro b hb
  have hm : |b| ≤ 2*heightScale H v a w s 1 := by
    rcases hb with rfl|hb
    · rw [abs_zero]
      positivity
    exact median_near hh hb
  refine ⟨hm,?_,?_⟩
  · have hf := (move_square h₁ hq one_pos hu hx univ (by simp) hm).1
    simpa using hf
  intro r hr S π A
  have hp := zero_lt_one.trans_le hr
  have hd : 0 < S := zero_lt_one.trans_le (scale_solution hH hv he hw hs hr).1
  exact any_square (envelope_tail hH hv he ha hw hs hq ht hr) hq
    (Real.rpow_pos_of_pos hp _) hd hx
    (hm.trans (mul_le_mul_of_nonneg_left (scale_min hH hv he hw hs hr) (by norm_num))) A

end TetrominoDeposition.Cell
