/- Le Chen. I12b. The two conclusions. -/
module

public import TetrominoDeposition.Sh.UprightCutCount.Norm
public import TetrominoDeposition.Sh.UprightCutCount.Family

@[expose] public section

namespace TetrominoDeposition.Sh

universe u

theorem uprightCutCount : UprightCutCount.{u} where
  sharp _ _ _ hs _ _ := Upright.Cuts.B2.sharp hs
  family _ := Upright.Cuts.B2.normalized

end TetrominoDeposition.Sh
