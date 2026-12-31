/-
Le Chen. One set of constants for all flat conclusions. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.FlatMono
public import TetrominoDeposition.Ages.FlatRatios
public import TetrominoDeposition.Ages.StationaryBounds
public import TetrominoDeposition.Ages.SpeedGap
public import TetrominoDeposition.Ages.Secants
import Mathlib.Tactic.NormNum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ages

open Graphical

namespace Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}

theorem flat_results {α : unitInterval} {a γ cap : ℝ} (hα : 0 < (α:ℝ))
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hγ : 0 < γ) (hi : AgeInput.{v} α a γ)
    (hcap : cap ∈ Ioo (0:ℝ) a) (hall : AllHorizons.{v} α a cap)
    (hf : FlatInput.{v} α) : FlatResults.{v} α a γ cap := by
  have h₀ : cap ∈ Ioc (0:ℝ) 1 := ⟨hcap.1,hcap.2.le.trans (ha.2.trans (by norm_num))⟩
  obtain ⟨ζ,A,b,L,hζ,hA,hb,hL,hr⟩ := flat_ratios hi ha.1 hcap.1 hall
  obtain ⟨d,D,hd,hD,hs⟩ := stationary_bounds hi ha.1 hcap.1 hall hζ hb hL hr hf
  obtain ⟨ξ,q,e,E,hξ,hq,he,hE,hgap⟩ :=
    speed_gap hi ha.1 h₀ hall hζ hA hb hL hd hD hr (hs le_rfl le_rfl) hf
  obtain ⟨P,k,M,hP,hk,hM,hphys⟩ := physical_secants hα ha hγ hi hcap hξ hq he hE
  let c := min (min b d) (min e k)
  let C := max (max L D) (max E M)
  have hc : 0 < c := lt_min (lt_min hb hd) (lt_min he hk)
  have hC : 0 < C := hL.trans_le ((le_max_left _ _).trans (le_max_left _ _))
  have hc₁ : c ≤ min b d := min_le_left _ _
  have hc₂ : c ≤ min e k := min_le_right _ _
  have hC₁ : max L D ≤ C := le_max_left _ _
  have hC₂ : max E M ≤ C := le_max_right _ _
  refine ⟨ζ,A,ξ,q,P,c,C,hζ,hA,hξ,hq,hP,hc,hC,?_⟩
  intro S _ X hx
  have hg := hgap S X hx
  obtain ⟨hp,hsec⟩ := hphys S X hx hg
  refine ⟨(hr S X hx).mono (hc₁.trans (min_le_left _ _)) ((le_max_left _ _).trans hC₁) ?_,
    hs (hc₁.trans (min_le_right _ _)) ((le_max_right _ _).trans hC₁) S X hx,
    hg.mono (hc₂.trans (min_le_left _ _)) ((le_max_left _ _).trans hC₂),
    hp.mono ((le_max_right _ _).trans hC₂),hsec.mono (hc₂.trans (min_le_right _ _))⟩
  intro t ht
  obtain ⟨_,_,_,_,hscores⟩ := hi.1.2
  obtain ⟨_,_,_,_,hv⟩ := hi.2
  have hu : |(0:ℝ)| ≤ a := (abs_zero (α:=ℝ)).le.trans ha.1.le
  exact (cutoff_pos (hv S X hx).2.1 hcap.1 (zero_lt_one.trans_le ht)
    (envelope_pos (θ:=1/8) (hscores S X hx).2.2 hu ht) 0).le

end Diagram

end TetrominoDeposition.Ages
