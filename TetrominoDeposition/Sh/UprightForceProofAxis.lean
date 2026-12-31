/-
Le Chen. T:sh-order, I10f. The return and confined gain estimates on one realization.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightForceProofConfined
public import TetrominoDeposition.Sh.UprightForceProofAxisLoss
public import TetrominoDeposition.Shells.ClockLaw.Closure
public import TetrominoDeposition.Shells.CuttingPlanarity.Closure
public import TetrominoDeposition.Shells.AxisShift.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Classical

namespace TetrominoDeposition.Sh.Upright.Forcing

open Graphical (Counts Time Clocks regular good)
open Shells Shells.Variables
open Cell (AxisZ)

open Repetition (copies marked)

universe u

theorem axis_supply {S : Scales} {g : ℝ → ℝ} (paths : UprightPaths.{u})
    (h : Dual.Standing S g) (tails : FixedTails.{u} (g 0) S.B) (hc : SlabCosts.{u} S g)
    (hr : RepeatedBarriers.{u} S (g 0)) (hwide : Wide.{u} S (g 0))
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) :
    AxisReturn ((P.prod P).map (copies N)) S (g 0) ∧
    AxisGain ((P.prod P).map (copies N)) S (g 0) := by
  have hm := marked hn
  have hw : Slab.World (P.prod P) (copies N) := Slab.model hn
  have mf : Measurable (copies N) := (Cell.stored_meas hm).prodMap (Cell.stored_meas hm)
  have cut : ∀ X, RegularAxis X → Cutting X := fun X hX => (cuttingPlanarity X hX).1
  have law : Diameter.ClockLaw ((P.prod P).map (copies N)) :=
    clockLawSupply axisShift 1 Ω P N (fun _ => full) hm
  have hb : Bins (P.prod P) (copies N) S (g 0) := by
    obtain ⟨C,c,t₀,hC,hc',_,ht⟩ := tails
    have hpen : TiltedPanel.Penalty.{u} (g 0) S.B t₀ C c :=
      fun Ω' _ P' _ N' hn' T ht' z hz => (ht Ω' P' N' hn' T ht' z hz).1
    exact ⟨c/2,Diameter.levelBound C (c/2),max S.t₀ t₀,half_pos hc',
      Tilted.levelBound_pos hC (half_pos hc'),le_max_left _ _,
      TiltedPanel.uniform_bins paths h.physical hC hc' hm hpen⟩
  have hcost := costs paths h hw hc
  have ret := return_gain mf hw.regular cut law (steady axisShift hm (g 0)) h.physical
    hcost hb (axis_repeated paths h.physical hr hw) (axis_loss paths h.physical hwide hw)
  exact ⟨ret,confined mf hw.regular cut law h.physical hcost ret⟩

end TetrominoDeposition.Sh.Upright.Forcing
