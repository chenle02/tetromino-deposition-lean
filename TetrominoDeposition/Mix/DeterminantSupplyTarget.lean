/- Le Chen. Second statement: L:mix-a76 from L:mix-exchange and the bounds
for the cut weights, for all fractions 0 < α ≤ 1. Statement only. Book, Chapter 19. -/
module

public import TetrominoDeposition.Mix.ExchangeRadiiTarget
public import TetrominoDeposition.Mix.DeterminantTarget

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Mix

/-- **L:mix-a76.** The sum over the first successful exchange (L:mix-swap) is proved without
constants in `Ordered`, and the identities of D1 are proved, so they are not inputs. E:mix-43 gives
the exponents. L:mix-cut-mass bounds the total mass, the cuts before the bulk and the truncation,
and L:mix-cut-late the cuts after it. All inputs are used on the space of the clocks, which is in
the lowest universe. The two totals depend on the law of the clocks only, so the conclusion holds
on every space. -/
def DeterminantSupply.{v} : Prop :=
  UniformScale.{0} → UniformPowerRatio.{0} → UniformCutWeights.{0} → UniformLateCuts.{0} →
    UniformRadii → UniformDeterminant.{v}

end TetrominoDeposition.Mix
