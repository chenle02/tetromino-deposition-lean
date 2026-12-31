/- Le Chen. Paths in one slab for a general move reward. -/
module

public import TetrominoDeposition.Sh.Slab.Exit
public import TetrominoDeposition.Sh.Slab.Readers

@[expose] public section

namespace TetrominoDeposition.Sh

theorem slabPaths : SlabPaths :=
  ⟨Slab.evolution, Slab.maxima, Slab.exitSite, Slab.boxReader, Slab.readers,
    Slab.rowReader, Slab.later, Slab.recovery⟩

end TetrominoDeposition.Sh
