/- Le Chen. III.2, Chapter 20. Use Q10 at the step duration and III.1 at the two endpoints. -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Estimates
public import TetrominoDeposition.Sh.AnchorCrossings.Slabs.III2.Follow

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Sh.Crossing.Slab.III2

open Graphical (Counts Time good regular ring Clocks)
open Shells Shells.Variables
open Cell (AxisZ)

universe u

lemma long_links (hV : AnchorInverseScale.{u}) (hJ : ShortJoin.{u}) :
    LongLinks.{u} := by
  intro g S hg hp
  obtain ⟨g',b,hb,C,c,t₁,hC,hc,ht₁,f,hpath,_,_,_,_,h⟩ := hV
  have eq := common_speed (g' := g') hg fun Ω _ P _ N hn => (h Ω P N hn).1
  subst g'
  apply Panel.two_bins facts hg hp hJ
  refine ⟨c,C,t₁,hc,hC,?_⟩
  intro Ω _ P _ N hn l top hl hB m hfit y x₀ hy hx ρ T
  have hpos := ht₁.trans_le hl
  have hscale : S.B l = b l := (hb.1 l hpos).2.2 _ hB (hp.inverse _ hpos)
  rw [hscale] at hB hy hx ⊢
  exact Panel.track_of_words hpath hc hC hn hl hB hfit y x₀ hy hx ρ T

end TetrominoDeposition.Sh.Crossing.Slab.III2
