/-
Le Chen. L:tt-return and P:tt-force from their declared inputs. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.GainFinal
public import TetrominoDeposition.Shells.GainConfined
public import TetrominoDeposition.Shells.ForceProof
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.CuttingPlanarity.Closure
public import TetrominoDeposition.Cell.ShortfallClosure

@[expose] public section

open MeasureTheory

namespace TetrominoDeposition.Shells

universe u

theorem gainSupply : GainSupply.{u} := by
  intro α hα Ω _ P _ N M hm h f R v S hS hc hB hR hin
  have hα' : 0 < (α:ℝ) := hα
  have mf : Measurable f := (Cell.stored_meas hm).prodMap (Cell.stored_meas hm)
  have cut : ∀ X, RegularAxis X → Cutting X := fun X hX => (cuttingPlanarity X hX).1
  have reg : ∀ᵐ w ∂R, RegularAxis (f w) := by
    filter_upwards [AxisShift.quiet_pair hm 0] with w hw using hw.1
  have law : Diameter.ClockLaw (R.map f) := clockLawSupply axisShift α Ω P N M hm
  obtain ⟨δ,t₁,c,hδ,_,hcD,hloss⟩ :=
    ForceLoss.history_loss hα' axisShift Cell.conditionalShortfall hin
  have ret : ReturnGain (R.map f) S (v 0) :=
    GainFinal.return_gain mf reg cut law (GainLaw.steady axisShift hm (v 0)) hS hc hB hR
      ⟨δ,t₁,c 1,hδ,hcD 1 le_rfl,fun t ht a y => hloss Ω P N M hm 1 le_rfl t ht a y⟩
  exact ⟨ret,GainConfined.confined mf reg cut law hS hc ret,
    ForceProof.force hα' hm hS hc Cell.conditionalShortfall hin⟩

end TetrominoDeposition.Shells
