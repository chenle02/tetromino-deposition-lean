/- Le Chen. Ordinary paths of square anchors. -/
module

public import TetrominoDeposition.Sh.Anchor.Agreement
public import TetrominoDeposition.Sh.Anchor.Extremes
public import TetrominoDeposition.Sh.Anchor.Keys
public import TetrominoDeposition.Sh.Anchor.Reader

@[expose] public section

namespace TetrominoDeposition.Sh

theorem Anchor.extremeReader : Anchor.ExtremeReader :=
  Anchor.reader_of_extremes Anchor.extremes

theorem anchorPaths : AnchorPaths :=
  ⟨Anchor.pathAgreement, Anchor.geometry, Anchor.ringUse, Anchor.insertStay,
    Anchor.listMaxima, Anchor.extremes, Anchor.extremeReader⟩

end TetrominoDeposition.Sh
