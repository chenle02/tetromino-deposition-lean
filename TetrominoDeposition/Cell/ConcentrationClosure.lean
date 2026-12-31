/-
Le Chen. Centred exponential moments and tails at a fixed sticky fraction. Book, Chapters 4
and 14. Time and tilt are physical throughout.
As in the passage-time arguments of D. J. Aldous, Weak Concentration for First Passage
Percolation Times on Graphs and General Increasing Set-valued Processes (2016), and T. Sudijono,
A Linear Variance Bound for Ballistic Deposition (2026), we bound the jumps of a conditional
mean. As we reveal more clock rings, less time remains until the fixed end time.
-/
module

public import TetrominoDeposition.Cell.TwoTails

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

/-- The physical incoming score on the line has centred exponential
moments for both signs, uniformly in a bounded range of tilts. -/
theorem scoreConcentration.{v} : ScoreConcentration.{v} := by
  intro α ha U hU D Ω _ P _ N B h u hu z t X m Y
  have hd : 1 ≤ D := gainBound_ge α hU
  have hc (θ : ℝ) (hθ : |θ| ≤ 1/(2*D)) :
      Integrable (fun ω => Real.exp (θ * Y ω)) P ∧
      (∫ ω, Real.exp (θ * Y ω) ∂P) ≤ Real.exp (D^2 * θ^2 * (t:ℝ)) :=
    centre_exp (m:=m t) (score_exp_int (cell_inputs h) .output u z t θ)
      (seed_comparison h ha hu hθ z t)
      (duration_change h ha hu (rescale_pos hd hθ).2 z t)
  refine ⟨fun θ hθ => ?_,fun r hr => two_tails hd t.coe_nonneg hr hc⟩
  exact ⟨(rescale_pos hd hθ).2,seed_comparison h ha hu hθ z t,hc θ hθ⟩

end TetrominoDeposition.Cell
