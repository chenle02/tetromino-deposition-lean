/-
Le Chen. One variance per step and the uniform error at each length. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Gaussian.VarianceApprox
public import TetrominoDeposition.Gaussian.DyadicEnergy
public import TetrominoDeposition.Gaussian.WalkClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Gaussian

open Graphical

/-- Conditional on the spatial profile estimates and the mixed bound. -/
theorem conditionalStepVariance : ConditionalStepVariance := by
  intro μ _ δ hd _ hp hm
  obtain ⟨hi,c,hc,hb⟩ := energy_bounds hp
  obtain ⟨C,hC,ha⟩ := energy_approx hp hm
  obtain ⟨D,K,hD,hK,h⟩ := dyadic_energy hc hC hd hb ha
  exact ⟨⟨D,hD.le⟩,hD,⟨K,hK,fun l hl => ⟨hi l hl,h l hl⟩⟩⟩

end TetrominoDeposition.Gaussian
