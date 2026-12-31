/-
Le Chen. The one-time Airy₁ distribution function at x is the GOE distribution function at 2x,
statement only.
-/
module

public import TetrominoDeposition.Goe.FlatAiryDefs
public import TetrominoDeposition.Goe.LawTarget

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.Goe

/-- At one observation time the Fredholm series of the extended Airy kernel above x is
F₁(2x). -/
def FlatSeries : Prop :=
  ∀ t x : ℝ, AiryFdd.kernelFredholmSeries (AiryFdd.airySiteMeasure {t})
    (AiryFdd.airyRankCutKer {t} fun _ => x) = goeCdf (2 * x)

end TetrominoDeposition.Goe
