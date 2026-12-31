/-
Le Chen. A missed interval incurs a uniform exponential loss. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Selected.PanelExposure
public import TetrominoDeposition.Shells.Selected.PanelSupply

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Diameter (Data)

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
  (D : Data Ω) {P : Measure Ω'} {X : ℝ → Ω' → ℝ}

lemma missBound (hl : Loss P X D.law D.read D.S D.v) (he : Exposure D.μ D.v) :
    MissBound D := by
  obtain ⟨c,d,hc,hd,h⟩ := panel_supply D hl
  refine ⟨c,d,hc,hd,?_⟩
  filter_upwards [h,eventually_gt_atTop 0] with r hs hr
  intro n hn T a hT ha hu m hm site offer right
  refine panel_exposure D he hr hn hT ha hu hm (Real.exp_pos _).le ?_
  intro b E hE
  obtain ⟨L,hL,hb⟩ := hs a ha n b
  rw [D.transport hE.1]
  refine le_trans ?_ hb
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  refine le_trans (measure_mono_ae ?_) (Measure.le_map_apply D.meas.aemeasurable _)
  filter_upwards [D.support,hL] with ω hω h₁ hh
  obtain ⟨p,hp⟩ := (hE.2 _ hω.1).mp hh
  exact panel_compare (D.cut _ hω.1) hr hn hp (L := fun i => L i (D.read ω)) h₁

end TetrominoDeposition.Shells.Selected
