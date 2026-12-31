/-
Le Chen. Book, Chapter 4. For the two score directions and the tie rule.
-/
module

public import TetrominoDeposition.Cell.FirstWinner
public import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

variable {n : Counts} {b : Marks} {side : EndFixed} {w : Window}
  {z x y i q : ℤ} {u v : ℝ} {p : ℤ × ℤ}

lemma real_choice_bound (hn : good n) (he : exactDepth n) (hp : p ∈ choices n b z w side) :
    |(side.start 0 p.1 : ℝ) - side.finish 0 p.1| ≤ 4 * (scoreDepth n z w side : ℝ) ∧
    (p.2 : ℝ) ≤ 4 * (scoreDepth n z w side : ℝ) := by
  obtain ⟨hd,hq⟩ := bound_choice hn he hp
  rw [← abs_ends side 0 p.1] at hd
  have hq' := (le_abs_self _).trans hq
  exact ⟨by exact_mod_cast hd,by exact_mod_cast hq'⟩

lemma score_bound (hn : good n) (he : exactDepth n) :
    lineScore n b z w side u ≤ 4 * (1 + |u|) * (scoreDepth n z w side : ℝ) := by
  obtain ⟨p,hp,eq⟩ :=
    (score_is_max (b := b) (z := z) (w := w) (side := side) (u := u) hn he).1
  obtain ⟨hd,hq⟩ := real_choice_bound hn he hp
  rw [← eq,pay]
  have hu := mul_le_mul_of_nonneg_left hd (abs_nonneg u)
  rw [← abs_mul] at hu
  exact (add_le_add hq ((le_abs_self _).trans hu)).trans (le_of_eq (by ring))

lemma compare_tilt (hn : good n) (he : exactDepth n) :
    lineScore n b z w side u - lineScore n b z w side v ≤
      4 * (scoreDepth n z w side : ℝ) * |u-v| := by
  obtain ⟨p,hp,eq⟩ :=
    (score_is_max (b := b) (z := z) (w := w) (side := side) (u := u) hn he).1
  have hle := (score_is_max (u := v) hn he).2 (mem_image_of_mem _ hp)
  rw [← eq]
  refine (sub_le_sub le_rfl hle).trans ((le_abs_self _).trans ?_)
  rw [pay,pay,add_sub_add_left_eq_sub,← sub_mul,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_right (real_choice_bound hn he hp).1 (abs_nonneg _)

theorem score_pointwise (hn : good n) (he : exactDepth n) (b : Marks) :
    PointwiseScores n b := by
  intro z w side u
  refine ⟨score_is_max hn he,least_winner hn he,lineScore_nonneg hn he,score_bound hn he,
    fun v => abs_sub_le_iff.mpr ⟨compare_tilt hn he,?_⟩⟩
  rw [abs_sub_comm u v]
  exact compare_tilt hn he

end TetrominoDeposition.Cell
