/- Le Chen. D1–D3, IV.1. The return estimate on the original product space. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Gain.Centre
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Square
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Test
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

/-- The unrestricted return in IV.1, conditional on the four named inputs. -/
theorem returnFromInputs : ReturnFromInputs.{u} := by
  intro hC hV hR hL g S hg hS Ω _ P _ N hn f
  have hm : MarkedClocks 1 P N (fun _ => full) := Mix.plain_clocks hn
  have mf : Measurable (Prod.map f f) := (Cell.stored_meas hm).prodMap (Cell.stored_meas hm)
  have reg : ∀ᵐ w ∂P.prod P, RegularAxis (Prod.map f f w) := by
    filter_upwards [AxisShift.quiet_pair hm 0] with w hw using hw.1
  have law := clockLawSupply axisShift 1 Ω P N (fun _ => full) hm
  have pen : Penalties (P.prod P) (Prod.map f f) S (g 0) := by
    obtain ⟨C,c,t₀,hC',hc,_,h⟩ := Slab.III2.fixed_tails hV hg hS
    have hp : Slab.III2.Panel.Penalty.{u} (g 0) S.B t₀ C c :=
      fun Ω' _ P' _ N' hn' T ht' z hz => (h Ω' P' N' hn' T ht' z hz).1
    exact ⟨c/2,Diameter.levelBound C (c/2),max S.t₀ t₀,half_pos hc,
      Tilted.levelBound_pos hC' (half_pos hc),le_max_left _ _,
      Slab.III2.Panel.uniform_bins Slab.III2.facts hS hC' hc hm hp⟩
  intro H hH
  obtain ⟨p,t₁,hp,ht₁,h⟩ := Gain.return_gain mf reg (fun X _ => CuttingPlanarity.cutting X)
    law (Gain.steady axisShift hm (g 0)) hS (square_costs hC hg hS hn hm) pen
    (hR g S hg hS Ω P N hn) (hL g S hg hS Ω P N hn) H hH
  refine ⟨p,t₁,hp,ht₁,fun t ht a y => (h t ht a y).trans ?_⟩
  have hr := odds_reads a t (g 0) (-(H*S.B t)) {y} {y}
  unfold odds
  rw [measureReal_def,Measure.map_apply mf hr.1,measureReal_def]
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [reg] with w hw hx
  obtain ⟨q,⟨hq,-⟩,h1,h2,h3⟩ := ((hr.2 _ hw).mp hx) y rfl y rfl
  exact ⟨q,⟨hq,h1,h2⟩,h3⟩

end TetrominoDeposition.Sh.Crossing.Confined
