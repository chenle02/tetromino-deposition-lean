/- Le Chen. D1–D3, IV.1. Apply the simultaneous square cost estimates away from the null faces. -/
module

public import TetrominoDeposition.Sh.AnchorSlabCostsTarget
public import TetrominoDeposition.Shells.AxisShift.Quiet

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined.Gain

open Graphical (Counts Clocks)
open Shells Shells.Diameter
open Cell (AxisZ Tag)
open Variables (Scales Shape)

universe u

/-- The failure probability on one clock space, including any fixed origin. -/
def Costs {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → AxisZ)
    (S : Scales) (v : ℝ → ℝ) : Prop :=
  ∃ B₀ : ℝ, 1 < B₀ ∧ ∀ ε : ℝ, ε ∈ Ioo (0:ℝ) (1/4) →
    ∃ (F : Shape) (C : ℝ) (k : ℕ), F.Valid S v B₀ ∧ 1 ≤ C ∧ 1 ≤ k ∧
      ∀ T : ℝ, S.t₀ ≤ T → ∀ a : ℝ, ∀ y : ℤ, ∀ u : ℝ, 1 ≤ u →
        P.real {ω | ¬ SlabCost.Comparison S (v 0) F ε C k a T y u (f ω)} ≤ C * Real.exp (-u)

lemma square_costs (h : AnchorSlabCosts.{u}) {g : ℝ → ℝ} {S : Scales}
    (hg : Cuts.Speed.{u} g) (hs : S.Physical g)
    {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {N : Ω → Counts} (hn : Clocks P N) (hm : MarkedClocks 1 P N (fun _ => full)) :
    let f := Cell.stored N (fun _ => full)
    Costs (P.prod P) (Prod.map f f) S g := by
  intro f
  obtain ⟨B₀,hB,hc⟩ := (h g S hg hs).2
  refine ⟨B₀,hB,fun ε hε => ?_⟩
  obtain ⟨F,C,k,hF,hC,hk,hprob⟩ := hc ε hε
  refine ⟨F,C,k,hF,hC,hk,fun T hT a y u hu => ?_⟩
  obtain ⟨E,_,_,he,hpass⟩ := hprob T (hs.t₀_ge.trans hT) a y u hu Ω P N hn
  refine le_trans ?_ he
  refine ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
  filter_upwards [AxisShift.quiet_pair hm a,AxisShift.quiet_pair hm (a+T)] with w h₁ h₂
  exact fun hfail hw => hfail (hpass _ h₁.1 (fun z => ⟨h₁.2 z,h₂.2 z⟩) hw)

end TetrominoDeposition.Sh.Crossing.Confined.Gain
