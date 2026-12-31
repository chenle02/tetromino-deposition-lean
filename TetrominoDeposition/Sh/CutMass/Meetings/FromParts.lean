/- Le Chen. V.2. Meetings with each extreme. Use one mesh, chosen before the priced list and
the clocks. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Assembly.Union
public import TetrominoDeposition.Shells.Selected.ClusterDecay
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

universe u

theorem fromParts : FromParts.{u} := by
  intro diam costs loss exposure g S hg hs D κ hD hκ
  obtain ⟨δ,C,t₁,hδ,hC,ht₁,hd⟩ := diam g S hg hs D κ hD hκ
  obtain ⟨c,d,r₀,hc,hd',hmiss⟩ := Assembly.miss loss exposure hg hs
  let θ := min κ δ / 8
  have hθ : 0 < θ := div_pos (lt_min hκ.1 hδ) (by norm_num)
  have hk : 2*θ < κ := by unfold θ; linarith only [min_le_left κ δ,hκ.1]
  have he : 2*θ < δ := by unfold θ; linarith only [min_le_right κ δ,hδ]
  have hε : 0 < θ/4 := by positivity
  obtain ⟨K,t₂,hK,_,hcost⟩ := costs g S hg hs D κ (θ/4) hD hκ hε
  have hb : 0 < 1-κ := by linarith only [hκ.2]
  have hready := (Selected.Cluster.scheme hθ hk he hc hd').and
    ((tendsto_rpow_atTop hb).eventually (eventually_ge_atTop (max S.t₀ r₀)))
  obtain ⟨t₃,ht₃⟩ := eventually_atTop.1 hready
  refine ⟨θ,θ/2,C+K+80,max t₁ (max t₂ t₃),hθ,half_pos hθ,by positivity,
    ht₁.trans (le_max_left _ _),?_⟩
  intro T hT A hA Ω _ P _ N hn
  obtain ⟨h₁,h₂,h₃⟩ := (show t₁ ≤ (T:ℝ) ∧ t₂ ≤ T ∧ t₃ ≤ T by
    simpa only [max_le_iff] using hT)
  have ht := ht₁.trans h₁
  obtain ⟨⟨M,m,r,h⟩,hr⟩ := ht₃ _ h₃
  obtain ⟨E,_,hp,hw⟩ := hd T h₁ A hA Ω P N hn
  obtain ⟨F,_,hq,hf⟩ := hcost T h₂ A hA Ω P N hn
  have hu := hr.trans h.duration
  obtain ⟨G,hG,hp',hm⟩ := Assembly.collect hs ht hθ hc hmiss h
    ((le_max_right _ _).trans hu) ((le_max_left _ _).trans hu) hn (A := A) hw hf
  refine ⟨G,hG,hp'.trans ?_,hm⟩
  have hd₁ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht
    (show -δ ≤ -(θ/2) by linarith only [he,hθ])) hC.le
  have hd₂ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le ht
    (show -(4:ℝ) ≤ -(θ/2) by linarith only [hk,hκ.2])) hK.le
  linarith only [hp.trans hd₁,hq.trans hd₂,h.decay (zero_lt_one.trans_le ht) hc]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings
