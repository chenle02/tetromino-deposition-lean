/-
Le Chen. Two ages and the mean size of a bond on the line. Book, Chapters 8, 12 and 14. Uses
L:exchange-starts (Chapter 10).
-/
module

public import TetrominoDeposition.Cell.CompareFlow
public import Mathlib.Algebra.BigOperators.Group.Finset.Interval

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- A discrete primitive, based at zero and built in both directions. -/
def cumulativeEdge (d : Profile ℝ) (z : ℤ) : ℝ :=
  Int.inductionOn' (motive:=fun _ => ℝ) z 0 0 (fun i _ v => v + d i)
    (fun i _ v => v - d (i-1))

lemma cumulative_step (d : Profile ℝ) (z : ℤ) :
    cumulativeEdge d (z+1) - cumulativeEdge d z = d z := by
  by_cases hz : 0 ≤ z
  · unfold cumulativeEdge
    rw [Int.inductionOn'_add_one hz]
    ring
  · have e : cumulativeEdge d (z+1-1) =
        cumulativeEdge d (z+1) - d (z+1-1) := by
      unfold cumulativeEdge
      rw [Int.inductionOn'_sub_one (show z+1 ≤ 0 by omega)]
    rw [add_sub_cancel_right] at e
    linarith

/-- The upper envelope of the two gradients, integrated once. -/
lemma upper_profile (f g : Profile ℝ) :
    ∃ h : Profile ℝ, Monotone (h-f) ∧ Monotone (h-g) ∧
      ∀ i, |(f-g) (i+1) - (f-g) i| =
        ((h-f) (i+1) - (h-f) i) + ((h-g) (i+1) - (h-g) i) := by
  let d := fun i => max (f (i+1) - f i) (g (i+1) - g i)
  refine ⟨cumulativeEdge d,monotone_int_of_le_succ fun i => ?_,
    monotone_int_of_le_succ fun i => ?_,fun i => ?_⟩
  · simp only [Pi.sub_apply]
    have e : f (i+1) - f i ≤ d i := le_max_left _ _
    linarith [cumulative_step d i]
  · simp only [Pi.sub_apply]
    have e : g (i+1) - g i ≤ d i := le_max_right _ _
    linarith [cumulative_step d i]
  · simp only [Pi.sub_apply]
    have e := cumulative_step d i
    dsimp only [d] at e
    rcases le_total (f (i+1) - f i) (g (i+1) - g i) with h|h
    · rw [max_eq_right h] at e
      rw [abs_of_nonpos (by linarith : f (i+1) - g (i+1) - (f i - g i) ≤ 0)]
      linarith
    · rw [max_eq_left h] at e
      rw [abs_of_nonneg (by linarith : 0 ≤ f (i+1) - g (i+1) - (f i - g i))]
      linarith

end TetrominoDeposition.Cell
