/-
Le Chen. T:sh-order, I13 R2. L:sh-i13. R2. A single grid event, uniform over both
classes, all eligible cuts and witnesses. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightRefillProofPass
public import TetrominoDeposition.Sh.UprightRefillProofSize

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function ProbabilityTheory
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill

open Graphical Shells Anchor Exchange Cuts CuttingPlanarity
open Shells.Variables (Scales radius)
universe u v
variable {S : Scales} {g : ℝ → ℝ} {ρ ζ b : ℝ} {d : Data} {o : Cut}

set_option maxHeartbeats 800000 in
theorem regular_radii (hs : S.Physical g) (hu : Swaps.Estimates.{u} S (g 0))
    (hρ : ρ ∈ Ioo 0 (1/2)) (hz : ζ ≤ ρ) (b : ℝ) : Regular.{u} S (g 0) ρ ζ b := by
  intro D₀ e J hD₀ he hj
  obtain ⟨θ,hθ,h⟩ := hu (1-ρ/2) (1-ρ/4) 8 (by linarith [hρ.2]) (by linarith [hρ.1])
    (by linarith [hρ.1])
  obtain ⟨U,G,hl,hpaths⟩ := h θ hθ le_rfl
  obtain ⟨Ω₀,_,P₀,_,N₀,B₀,h₀⟩ := Cell.bits_exist.{0} 1
  obtain ⟨μ,hμ,hm,-⟩ := Cell.Chord.build_model h₀
  obtain ⟨hloc,hex,hgood⟩ := Films.tests hm hl
  obtain ⟨T,K,hT,hK,ht⟩ := filled_rate hρ (show 0 < J+6 by linarith) he.1
  obtain ⟨Z,hZ,hfreq⟩ := BandLaw.high_frequency hm hloc hex hθ hT
  obtain ⟨D,C₁,A,L,hD,hC,hcd,hd,hA,hL,hcon⟩ := constants hρ hZ hD₀ hpaths
  refine ⟨D,C₁,A+L+1,A+L+1,hD,hC,hcd,hd,by linarith,le_rfl,fun ε hε => ?_⟩
  obtain ⟨δ,δ₁,δ₂,hδ,hc⟩ := hcon ε hε
  obtain ⟨n₀,hn₀⟩ := eventually_atTop.mp
    ((hc.and (nonempty_scales hρ)).and (prepare (ζ := ζ) hs hρ b))
  have he' := he.1
  refine ⟨δ,6*((1+40/e)*K),max 1 n₀,hδ,by positivity,le_max_left _ _,?_⟩
  intro Ω _ P _ N hp d hn hd'
  obtain ⟨⟨hctrl,hI⟩,hready⟩ := hn₀ d.n ((le_max_right _ _).trans hn)
  refine grid hp hd' (by linarith [hρ.2]) he' hK ?_
  intro z _
  obtain ⟨E,hE,hb,hw⟩ := Films.sample hm hp hgood hfreq (boxes d S D z)
    (pivot d z) z.2 he' hI (ht d.n hd'.1.1)
  refine ⟨E,hE,hb,fun x hx => ⟨(hw x hx).1,?_⟩⟩
  rintro o ho rfl _
  exact (hw x hx).2.imp le_rfl fun j hj hj' _ hw' =>
    hctrl.works hs hD₀ hcd hA hL hj (hready d rfl hd' o ho j hj) hw' hj'

end TetrominoDeposition.Sh.Upright.Refill
