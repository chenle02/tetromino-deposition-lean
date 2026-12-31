/- Le Chen. D1–D3, IV.1. The exact event and product law. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Insert
public import TetrominoDeposition.Sh.Physical
public import TetrominoDeposition.Cell.Uncoloured

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory ProbabilityTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Crossing.Confined

open Graphical Shells Shells.Diameter
open Cell (AxisZ Tag)
open Refill (cost)

universe u

/-- The lower probability of the centre return is the only numerical
estimate missing here. The reader exists without such a bound and gives
an equality of masses for every fixed box. -/
theorem return_event (S : Variables.Scales) (v D t a : ℝ) (z : ℤ) :
    let R := Region.mk a (a+t) (siteWindow z (D*S.W t))
    let H := fun X => ∃ h : History, Endpoints X none (before a) (before (a+t)) z z h ∧
      h.Confined none R.sites ∧ cost v h ≤ -S.B t
    ∃ E : Set AxisZ, Reads H E ∧ R.Local (fun X => X ∈ E) ∧ R.Increasing E ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N →
        let f := Cell.stored N (fun _ => full)
        let Q := P.map f
        (Q.prod Q).real E = (P.prod P).real {w | H (Prod.map f f w)} := by
  intro R H
  obtain ⟨E,hE⟩ := link_read (before a) (before (a+t)) R.sites z z v (-S.B t)
  refine ⟨E,hE,link_local hE,link_increasing hE R,?_⟩
  intro Ω _ P _ N hn f Q
  have hm : Measurable f := Cell.stored_meas
    (Cell.all_true (physicalInputs Ω P N hn (10,false) (Or.inl rfl)))
  unfold Q
  rw [measureReal_def,measureReal_def,Measure.map_prod_map _ _ hm hm,
    Measure.map_apply (hm.prodMap hm) hE.1]
  refine congrArg ENNReal.toReal (measure_congr ?_)
  filter_upwards [(Measure.quasiMeasurePreserving_fst (ν := P)).ae (regular_ae hn),
    (Measure.quasiMeasurePreserving_snd (μ := P)).ae (regular_ae hn)] with w h₁ h₂
  have hx : RegularAxis (Prod.map f f w) := ⟨N w.1,N w.2,full,full,h₁,h₂,rfl⟩
  exact hE.2 _ hx

end TetrominoDeposition.Sh.Crossing.Confined
