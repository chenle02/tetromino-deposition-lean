/- Le Chen. D1–D3, conditional on the probability estimate in IV.1(1). -/
module

public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Target
public import TetrominoDeposition.Sh.AnchorCrossings.Confined.Return

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set

namespace TetrominoDeposition.Sh.Crossing

open Graphical Shells

universe u

/-- Apply the all-pairs bound to the centre pair on the original samples.
The event on records has exactly the mass of that pair's test. -/
theorem confinedReturn (gain : Confined.UnitGain.{u}) : Parts.ConfinedReturn.{u} := by
  intro g S hg hs Ω _ P _ N hn Q
  obtain ⟨D,p,t₁,hD,hp,h₁,hgain⟩ := gain g S hg hs Ω P N hn
  refine ⟨D,p,t₁,hD.le,hp,h₁,?_⟩
  intro t ht a z R
  obtain ⟨E,he,hl,hi,hm⟩ := Confined.return_event.{u} S (g 0) D t a z
  refine ⟨E,he,hl,hi,?_⟩
  have hz : z ∈ siteWindow z (S.W t) := by
    change |(z:ℝ) - z| ≤ (S.B t)^2
    rw [sub_self,abs_zero]
    exact sq_nonneg _
  change p ≤ ((P.map (Cell.stored N (fun _ => full))).prod
    (P.map (Cell.stored N (fun _ => full)))).real E
  rw [hm Ω P N hn]
  exact (hgain t ht a z).trans (measureReal_mono (fun _ h => h z hz z hz))

end TetrominoDeposition.Sh.Crossing
