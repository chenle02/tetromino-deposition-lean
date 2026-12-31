/- Le Chen. T:sh-order. -/
module

public import TetrominoDeposition.Sh.AnchorLimitProof

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Sh

/-- **Q0.** The probability layer for anchor scores. -/
theorem anchorLayer.{u} : AnchorLayer.{u} :=
  ⟨Anchor.anchorReader,Anchor.anchorDepth,Anchor.anchorReaches,Anchor.anchorMoments,
    Anchor.anchorLaws,Anchor.anchorRestart,Anchor.anchorMeans,Anchor.anchorLimit⟩

end TetrominoDeposition.Sh
