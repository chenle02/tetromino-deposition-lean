/-
Le Chen. Expected maximum length of a marked strip list. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripMaximumTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Chord

namespace StripMaximum

/-- The cutoff is independent of the realization and the scales in
the division. The linear term pays for the retained radius. -/
lemma growth (C : ℝ) :
    ∀ᶠ H : ℝ in atTop, 1 ≤ H ∧ 3 ≤ base H ∧ 4*Real.exp 2*(2*C+1) ≤ base H ∧
      2067 + 20000*(divisions H + 2) ≤ base H := by
  have ht := tendsto_exp_mul_div_rpow_atTop 1 (Real.log 2) (Real.log_pos (by norm_num))
  filter_upwards [eventually_ge_atTop (1:ℝ),
    ht.eventually_ge_atTop 3000000,ht.eventually_ge_atTop (4*Real.exp 2*(2*C+1))]
    with H hH h₁ h₂
  have hh : 0 < H := zero_lt_one.trans_le hH
  rw [Real.rpow_one] at h₁ h₂
  have ha : 3000000*H ≤ base H := by
    rw [base,Real.rpow_def_of_pos (by norm_num)]
    exact (le_div_iff₀ hh).mp h₁
  refine ⟨hH,by linarith,?_,by unfold divisions; linarith⟩
  have hp : 0 < base H := by unfold base; positivity
  rw [← Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)] at h₂
  exact h₂.trans (div_le_self hp.le hH)

end StripMaximum

end TetrominoDeposition.Cell
