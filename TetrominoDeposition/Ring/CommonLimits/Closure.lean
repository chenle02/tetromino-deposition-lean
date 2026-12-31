/-
Le Chen. Common limits at fixed width for both clocks and readouts.
-/
module

public import TetrominoDeposition.Ring.CommonLimits.Experiment
public import TetrominoDeposition.Ring.MeanRates.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Ring

/-- Retain the single rate from before projecting any limits. -/
theorem commonLimits.{u} : CommonLimits.{u} := by
  intro α ha L _ hl μ γ
  obtain ⟨σ₂, _, hσ, _, caller⟩ := meanRates.{u} α ha L hl
  refine ⟨σ₂, hσ, CommonLimits.witness α L hl, ?_⟩
  intro S _ P _ Z hz F
  obtain ⟨hc, hm, hlim, ht⟩ := caller S P Z hz
  refine ⟨fun n => ⟨(hc.1 n).1, hm n⟩, ⟨hc.2, hlim⟩, ?_⟩
  intro N hn H
  obtain ⟨hclock, hmean, hrate⟩ := ht N hn
  exact ⟨fun t => ⟨hclock.1 t, hmean t⟩, hclock.2.2.2, hrate⟩

end TetrominoDeposition.Ring
