/-
Le Chen. The second norm used in the first allowance. Book, Chapters 14 and 15.
-/
module

public import TetrominoDeposition.Cell.CenteredScoresTarget
public import TetrominoDeposition.Cell.CenteredScores.Tail
public import TetrominoDeposition.Cell.FixedTestsMean
public import TetrominoDeposition.Cell.FixedVarianceMoment

@[expose] public section

open MeasureTheory

namespace TetrominoDeposition.Cell

open Graphical

universe u

/-- The search bound supplies one constant before the space and age.
No division by the age is needed, even at the empty time interval. -/
theorem centeredScoresSupply : CenteredScoresSupply.{u} := by
  intro α _
  refine ⟨Real.sqrt 48 * (4 + 96 * Real.exp 1), by positivity, ?_⟩
  intro Ω _ P _ N M h v s
  have hm : AEMeasurable (FixedTests.cen N M (v 0) s) P :=
    (fromZero_int (cell_inputs h) .output 0 0 s).aemeasurable.sub aemeasurable_const
  have hb : 0 < (4 + 96 * Real.exp 1) * (1 + (s : ℝ)) := by positivity
  obtain ⟨hi, he⟩ := FixedVariance.second hm zero_lt_one zero_lt_one hb (by
    intro z hz
    rw [one_mul, one_mul]
    exact ScoreControl.tail h s z hz)
  have h₂ := (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr hi
  refine ⟨h₂, ?_⟩
  rw [FixedTests.l2_eq h₂]
  refine (Real.sqrt_le_sqrt he).trans_eq ?_
  rw [show 2 * FixedVariance.weight 1 1 = 48 by norm_num [FixedVariance.weight],
    Real.sqrt_mul (by norm_num), Real.sqrt_sq hb.le, mul_assoc]

end TetrominoDeposition.Cell
