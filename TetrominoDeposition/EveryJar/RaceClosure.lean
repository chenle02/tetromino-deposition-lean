/-
Le Chen. T:line-variance (c). Book, Chapter 13.
-/
module

public import TetrominoDeposition.EveryJar.Race.Cut
public import TetrominoDeposition.EveryJar.Race.Image
public import TetrominoDeposition.EveryJar.Race.Maximum
public import TetrominoDeposition.EveryJar.Race.Word

@[expose] public section

set_option autoImplicit false

namespace TetrominoDeposition.EveryJar

/-- Backward search, its maximum, and the moving-cut comparison. -/
theorem jarRace : JarRace :=
  ⟨Race.image_of Race.nextCut, Race.word, Race.maximum⟩

end TetrominoDeposition.EveryJar
