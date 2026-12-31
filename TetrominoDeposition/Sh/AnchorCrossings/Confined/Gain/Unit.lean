/- Le Chen. D1–D3, IV.1. The all-pairs unit gain on the original product space. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Quarters
public import TetrominoDeposition.Mix.PathSumCount
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.CuttingPlanarity.Cutting
public import TetrominoDeposition.Shells.AxisShift.Closure

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined

open Graphical (Counts Clocks)
open Shells Gain

universe u

/-- IV.1(1) with A = H = 1, conditional on III.3 and the square return. -/
theorem fromReturn : FromReturn.{u} := by
  intro hc hr g S hg hs Ω _ P _ N hn f
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have mf : Measurable (Prod.map f f) := (Cell.stored_meas hm).prodMap (Cell.stored_meas hm)
  have reg : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map f f w) := by
    filter_upwards [AxisShift.quiet_pair hm 0] with w hw using hw.1
  have law := clockLawSupply axisShift 1 Ω P N (fun _ => full) hm
  refine unit_gain mf reg (fun X _ => CuttingPlanarity.cutting X) law hs
    (square_costs hc hg hs hn hm) ?_
  intro H hH
  obtain ⟨q,t₁,hq,ht,h⟩ := hr g S hg hs Ω P N hn H hH
  refine ⟨q,t₁,hq,ht,fun t ht' a z => ?_⟩
  rw [return_odds mf reg]
  exact h t ht' a z

end TetrominoDeposition.Sh.Crossing.Confined
