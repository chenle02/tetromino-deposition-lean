/-
Le Chen. Choose the Gaussian walk once for all lengths. The comparison follows
sections 32 and 38 of the all-sticky draft directed by James Stephens.
-/
module

public import TetrominoDeposition.Gaussian.CommonWalkTarget
public import TetrominoDeposition.Gaussian.StepClosure

@[expose] public section
noncomputable section

open MeasureTheory
open scoped NNReal

namespace TetrominoDeposition.Gaussian

/-- The reduced exponent works uniformly, including at length one. -/
theorem commonWalkSupply : CommonWalkSupply := by
  intro μ _ δ hδ prof mixed
  let e : ℝ := min δ (1/2)
  have pos : 0 < e := lt_min hδ (by norm_num)
  have half : e ≤ 1/2 := min_le_right _ _
  have reduced : Mixed μ e := by
    obtain ⟨C, hC, bound⟩ := mixed
    refine ⟨C, hC, ?_⟩
    intro n k hk hkn I hI sub f
    obtain ⟨hint, h⟩ := bound n k hk hkn I hI sub f
    have hn : 1 ≤ (n : ℝ) := by exact_mod_cast hk.trans hkn
    have he : e ≤ δ := min_le_left _ _
    exact ⟨hint, h.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hn (by linarith only [he])) hC.le)⟩
  obtain ⟨D, step⟩ := conditionalStepVariance μ e pos half prof reduced
  obtain ⟨ν, prob, walk⟩ := walkExists D step.1
  exact ⟨pos, half, reduced, D, ν, step, prob, walk⟩

end TetrominoDeposition.Gaussian
