/- Le Chen. V.4. From V.2 and the flat increment estimates to a common site for all lists. -/
module

public import TetrominoDeposition.Sh.CutMass.Site.Uniform
import TetrominoDeposition.Sh.AnchorLawsProof

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply

open Graphical Anchor

universe u

theorem siteFromMeetings : SiteFromMeetings.{u} := by
  refine Site.uniform (fun _ _ _ _ _ h i => shift_clocks h i) ?_
  intro i x n T
  exact congrArg (fun X : AnchorField => (X x (Cell.initialWindow T)).2 .output 0)
    (field_shift (n := n) (ρ := 1) ⟨zero_le_one,le_rfl⟩ i)

theorem commonSite (hq : AnchorSpatialMoments.{u}) (hv : ExtremeMeetings.{u}) :
    CommonSite.{u} :=
  siteFromMeetings hq hv

end TetrominoDeposition.Sh.Cuts.Parts.Supply
