/-
Le Chen. T:sh-order, I10i V.2. Uniform exponential loss for a missed piece. Book, Chapter
20. Adapts Shells.Selected.Panel.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.PanelExposure
public import TetrominoDeposition.Sh.UprightMeet.PanelSupply

@[expose] public section
noncomputable section

open MeasureTheory Filter

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Shells
open Shells.Variables (Scales)

universe u

lemma missBound {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g)
    (hl : Loss.{u} S (g 0)) (hw : Winners.{u}) : MissBound.{u} S (g 0) := by
  obtain ⟨c,d,hc,hd,h⟩ := panel_supply hs hl
  refine ⟨c,d,hc,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with r h₀ hr
  intro n hn T a hT ha hu m hm site offer right Ω _ P _ N hN f
  let Q := P.map f
  let _ : IsProbabilityMeasure Q := axis_prob hN
  refine panel_exposure hN hw hr hT ha hu hm (Real.exp_pos _).le ?_
  intro b E hE
  change (Q.prod Q).real E ≤ Real.exp (-c*n)
  obtain ⟨L,hL,hb⟩ := h₀ a ha n b Ω P N hN
  have htr : (Q.prod Q).real E = (P.prod P).real {ω | Prod.map f f ω ∈ E} :=
    axis_transport hN hE.1
  rw [htr]
  refine le_trans ?_ hb
  apply ENNReal.toReal_mono (measure_ne_top (Q.prod Q) _)
  rw [show Q.prod Q = (P.prod P).map (Prod.map f f) from axis_law hN]
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply
    ((axis_meas hN).prodMap (axis_meas hN)).aemeasurable _)
  filter_upwards [axis_support hN,hL] with ω hω h₁ hh
  obtain ⟨p,hp⟩ := (hE.2 _ hω.1).mp hh
  exact panel_compare (CuttingPlanarity.cutting _) hr hn hp
    (L := fun i => L i (Prod.map f f ω)) h₁

end TetrominoDeposition.Sh.Upright.Trace.Meet
