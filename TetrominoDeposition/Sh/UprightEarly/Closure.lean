/- Le Chen. I12b. Assemble the conclusions. -/
module

public import TetrominoDeposition.Sh.UprightEarly.Moments
public import TetrominoDeposition.Sh.UprightEarly.Family
public import TetrominoDeposition.Sh.UprightEarly.Exclude

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh
universe u
open Upright.Cuts

theorem uprightEarly : UprightEarly.{u} where
  pairs := readers
  sizes P _ _ hs := ⟨sizeTails P hs,crude P hs⟩
  early P _ _ hs hi :=
    ⟨early P hs hi,familyEarly P (sizeTails P hs) (early P hs hi)⟩

end TetrominoDeposition.Sh
