/-
Le Chen. The three helpers of `Mix/SlabToolsTarget.lean` together.
-/
module

public import TetrominoDeposition.Mix.SlabReach
public import TetrominoDeposition.Mix.SlabFieldBox

@[expose] public section

namespace TetrominoDeposition.Mix

theorem slabTools.{v} : SlabTools.{v} := ⟨reachTest,slabFieldBox,blockTests⟩

end TetrominoDeposition.Mix
