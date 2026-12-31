/-
Le Chen. T:line-variance. Pass the logarithmic lower bound to the line using the G3
variance transfer. Book, Chapters 1 and 12.
-/
module

public import TetrominoDeposition.LineVariance.CountLowerRank
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Filter
open scoped Topology

namespace TetrominoDeposition.LineVariance

open Graphical

universe u

namespace CountLower

/-- G3 is used only for the limit of the full variance. Both error
terms tend to zero at the same fixed time, including time zero. -/
lemma limit (transfer : PoissonVarianceTransfer.{u}) : LineLogLimit.{u} := by
  intro μ _ Ω _ P _ N B h t
  let c := Real.log (1 + 8 * (t : ℝ)) / 32
  have ht : Tendsto (fun i : ℕ => (t : ℝ) / ((i + 9 : ℕ) : ℝ)) atTop (𝓝 0) :=
    (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 9)).const_div_atTop _
  have hc : Tendsto (fun i : ℕ => c - Real.sqrt ((t : ℝ) / ((i + 9 : ℕ) : ℝ)) / 4 -
      (t : ℝ) / ((i + 9 : ℕ) : ℝ)) atTop (𝓝 c) := by
    simpa only [Real.sqrt_zero, zero_div, sub_zero] using
      ((tendsto_const_nhds (x := c)).sub (ht.sqrt.div_const 4)).sub ht
  exact le_of_tendsto_of_tendsto' hc (transfer μ Ω P N B h t) fun i =>
    (poisson count (i + 9) (by omega) μ t).2.2.2

lemma line (transfer : PoissonVarianceTransfer.{u}) : LineVarianceLower.{u} := by
  intro μ _ Ω _ P _ N B h t
  refine le_trans ?_ (limit transfer μ Ω P N B h t)
  have h₀ := Real.log_nonneg (show (1 : ℝ) ≤ 1 + (t : ℝ) by exact le_add_of_nonneg_right t.coe_nonneg)
  have h₁ := Real.log_le_log (show 0 < 1 + (t : ℝ) by positivity)
    (show 1 + (t : ℝ) ≤ 1 + 8 * (t : ℝ) by linarith [t.coe_nonneg])
  linarith only [h₀, h₁]

end CountLower

/-- All finite-ring estimates are unconditional. Both line conclusions accept exactly the G3
clause at the ambient clock universe. -/
theorem countLowerBounds : CountLowerBounds.{u} :=
  ⟨CountLower.suffix, CountLower.rank, CountLower.count, CountLower.poisson CountLower.count,
    CountLower.limit, CountLower.line⟩

end TetrominoDeposition.LineVariance
