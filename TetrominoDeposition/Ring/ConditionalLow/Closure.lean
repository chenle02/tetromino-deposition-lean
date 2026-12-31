/-
Le Chen. A common shortfall for every start in a fixed number of widths. Book, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.ConditionalLow.Bound
public import TetrominoDeposition.Ring.ConditionalLow.Projection
public import TetrominoDeposition.Ring.ConditionalLow.Scales
public import TetrominoDeposition.Ring.ConditionalBox.Closure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring

open Graphical Lift Shortfall

/-- The insertion argument concerns both the required visit on the full
interval and every free-end shortfall on a shorter interval. The event
then transfers to the ring by complementing the strict lift test. -/
theorem conditionalLow.{u} : ConditionalLow.{u} := by
  intro α ha
  obtain ⟨exist,box⟩ := conditionalBox.{u}.2 α ha
  refine ⟨exist,?_⟩
  intro B t₀ a R A c hr hA hc δ t₁ p hδ hp D K hD hK
  obtain ⟨C,hC,hbox⟩ := box B t₀ a R A c hr hA hc
  obtain ⟨r,d₀,hr',hd₀,hcharge⟩ := Escape.parameters hC
  obtain ⟨d,hd,hd',hD',hK',htail⟩ := choose_distance hC hr' hD hK d₀
  obtain ⟨k,Z,S,hk,hZ,hS,hscale⟩ := scales (t₁:=t₁) hr hδ hK hd
  have hpos := hp Z hZ
  refine ⟨S,(1/2) * (p Z)^k,hS,by positivity,?_⟩
  intro Ω _ P _ N M hm v hpen hb s hs b I h F
  have ht := hS.trans hs
  have hB := hr.2.2.2.1 _ ht
  obtain ⟨hl,hw,he⟩ := hscale _ hs
  have proj := projection ha hm s (D*b^2) (K*b)
  refine ⟨proj.1,?_,proj.2⟩
  apply Shortfall.line_bound hm hb hB hk hZ hpos hK' hl hw he
  refine (Escape.far_bound (show (0 : Time) ≤ s from bot_le)
    hB hC hd₀ hcharge hd' hD' ?_).trans htail
  intro V u hV hu
  have ht' : t₀ ≤ (s:ℝ) - ((0:Time):ℝ) := by simpa using ht
  have test := (hbox Ω P N M hm hpen 0 s bot_le ht' 0 V u hV hu).2
  simpa only [v,NNReal.coe_zero,sub_zero] using test

end TetrominoDeposition.Ring
