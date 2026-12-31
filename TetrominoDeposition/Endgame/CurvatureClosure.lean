/-
Le Chen. The three conditional conclusions for one response and one variance. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureLower

@[expose] public section

namespace TetrominoDeposition.Endgame

/-- The fixed-age derivative, comparison at all large ages and
covariance estimate uniform over the admissible integer radii. -/
theorem conditionalCurvature.{u} : ConditionalCurvature.{u} := by
  intro α _ ν _ d hd hw Ω _ P _ D hc _ hs ho hl
  obtain ⟨hdiff,hcov,C,hC,hu⟩ := Curvature.covariance_upper hd hw hc hs hl
  obtain ⟨c,hc',hl'⟩ := Curvature.response_lower hd hw hc hs ho hl
  exact ⟨hdiff, ⟨c,C,hc',hC,hl'.and hu⟩, hcov⟩

end TetrominoDeposition.Endgame
