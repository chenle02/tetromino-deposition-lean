/-
Le Chen. Limiting variance rates for the spatial mean of a fixed ring. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.MeanRates.Transfer
public import TetrominoDeposition.Ring.ModelClosure
public import TetrominoDeposition.Ring.ClockRateClosure
public import TetrominoDeposition.Cell.OneCellLaw

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical

/-- Choose the coefficients from the column rates before choosing
a probability space. Use them for the mean under both clocks. -/
theorem meanRates.{u} : MeanRates.{u} := by
  intro α hα L _ hL μ γ
  obtain ⟨hw, ha, _⟩ := modelAndClocks.{u} L hL
  have had : Admissible L μ := ha α
  have hp : 0 < interactionMass μ := by
    unfold interactionMass
    rw [Cell.cell_mass]
    exact hα
  obtain ⟨_, _, _, σ₂, C, hσ, hC, hcol⟩ := heightRates.{u} L μ had hp
  refine ⟨σ₂, C, hσ, hC, ?_⟩
  intro S _ P _ Z hz Y
  obtain ⟨hc, ht⟩ := hcol S P Z hz
  obtain ⟨bn, bt⟩ := (ringSpread.{u} L μ had hp).2 S P Z hz
  have hn := mean_rate_of_spread P μ (fun n ω => height (Z ω) n) (fun n : ℕ => (n : ℝ))
    tendsto_natCast_atTop_atTop (statistics_fixed hw had hz) bn hc.2
  refine ⟨hc, hn.1, hn.2, ?_⟩
  intro N law U
  have hr := ht N law
  refine ⟨hr, ?_⟩
  exact mean_rate_of_spread P μ (fun t ω => height (Z ω) (N t ω)) (fun t : Time => (t : ℝ))
    (NNReal.tendsto_coe_atTop.mpr tendsto_id)
    (fun t => statistics_height hw had hz (law t).1 (law t).2.1
      (poisson_memLp (law t).1 (law t).2.2))
    (fun t => bt (N t) (law t).1 (law t).2.1 t (law t).2.2) hr.2.2.2

end TetrominoDeposition.Ring
