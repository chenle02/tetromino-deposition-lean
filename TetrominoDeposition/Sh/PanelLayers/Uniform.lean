/-
Le Chen. Square V.3 Chapter 20. One centered estimate in a single realization gives one
simultaneous reader for all independent prices, centers and count realizations.
-/
module

public import TetrominoDeposition.Sh.PanelLayers.Scale
public import TetrominoDeposition.Sh.PanelLayers.Law
public import TetrominoDeposition.Sh.PanelLayers.Shift

@[expose] public section
noncomputable section
open MeasureTheory Set Filter

namespace TetrominoDeposition.Sh.PanelLayers
open Graphical Shells
open Variables (Scales)

universe u
variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {S : Scales}

lemma uniform_layers (hN : Clocks P N)
    (est : ∀ K : ℝ, 1 ≤ K → ∀ ρ δ : ℝ, 0 < ρ → 0 < δ →
      ∀ᶠ M : ℕ in atTop, ∀ᶠ T : ℝ in atTop, 0 < T ∧
        Center P N T (K*S.W T) ((M:ℝ)^(-(1:ℝ)/2)*S.B T) (ρ*S.W T) δ) :
    AnchorPanel.PairLayers.{u} S := by
  intro K hK ρ δ hρ hδ
  filter_upwards [est K hK ρ δ hρ hδ] with M hM
  filter_upwards [hM] with T hT a ha y m ends hf
  let b := (M:ℝ)^(-(1:ℝ)/2)*S.B T
  let w := ρ*S.W T
  let l := fun j => ((ends j).1-y,(ends j).2-y)
  have fit : ∀ j, |((l j).1:ℝ)| ≤ K*S.W T ∧ |((l j).2:ℝ)| ≤ K*S.W T := by
    intro j
    simpa only [l,Int.cast_sub] using hf j
  obtain ⟨E,hE,he⟩ := read_wide a T b w ends
  refine ⟨E,hE,he,?_⟩
  intro Ω' _ Q _ N' hN'
  have hs := Anchor.shift_clocks hN' y
  have bound (r : Fin m → ℝ) : Q.real {ω | (r,N' ω) ∈ E} ≤ δ := by
    have hp := (same_wide hs hN a T b w l r).trans_le (hT.2 a ha m l fit r)
    refine le_trans ?_ hp
    apply ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)
    filter_upwards [(depth_and_good hN').2] with ω hω hu
    exact shift_wide hω y ((he _ hω _).mp hu)
  exact ⟨bound,random_prices hE hN'.1 bound⟩

end TetrominoDeposition.Sh.PanelLayers
