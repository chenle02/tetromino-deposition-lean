/-
Le Chen. The law of one jump time of the flat sequential exclusion process, statement only.
-/
module

public import TetrominoDeposition.Goe.FlatTasepDefs
public import TetrominoDeposition.Goe.GeoModelTarget

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.Goe

/-- Particle i has made at least k jumps by time N with the probability that the passage time
`Geo.flatTime w k i` is at most N, for independent fair weights. -/
def JumpTimeCdf : Prop :=
  ∀ (T : Type) [MeasurableSpace T] (μ : Measure T) [IsProbabilityMeasure μ]
    (w : T → Geo.Weights), Geo.FairWeights μ w → ∀ (N k : ℕ) (i : ℤ),
    (AiryFdd.flatPosLaw N {i}).real
        {x | AiryFdd.flatInitial i + k ≤ x ⟨i, Finset.mem_singleton_self i⟩} =
      μ.real {τ | Geo.flatTime (w τ) k i ≤ N}

end TetrominoDeposition.Goe
