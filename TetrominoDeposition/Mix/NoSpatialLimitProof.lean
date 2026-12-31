/-
Le Chen. Proof of T:no-spatial-limit. Book, Chapter 12.
-/
module

public import TetrominoDeposition.Mix.NoSpatialLimitTarget
import TetrominoDeposition.Mix.NoSpatialLimit.Gap
import TetrominoDeposition.Mix.NoSpatialLimit.Mesh

@[expose] public section

namespace TetrominoDeposition.Mix

universe u v

/-- Independent limits at distinct moving sites and the spatial obstruction. -/
theorem noSpatialLimit : NoSpatialLimit.{u,v} := by
  intro α T τ _ ha hT hA hτ Ω _ P _ N B H hc hp Y
  refine ⟨?_, SpatialLimit.movingSites ha hT hA hc hp τ⟩
  intro c h _ hh K X hX S _ Q _ Z hZ
  exact SpatialLimit.meshObstruction (Y := fun n ω j => Y n ω j (c n)) hh
    (SpatialLimit.gapPositive ha hT hA hc hp hτ c 1 one_pos) X hX Q Z hZ

end TetrominoDeposition.Mix
