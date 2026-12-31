/- Le Chen. Law invariance of the line speed: lineSpeed (hence the velocity v of `Joins`) depends
on α only, not on the space carrying the marked clocks. Route: `Cell.input_law`, then `marks`, then
`readScores` a.e. equal to `scores` on each side (`scores_eq`, `search_event`), `integral_eq` for
each m at (0, initialWindow (m+1), side, u), then `lineSpeed` as the supremum. -/
module

public import TetrominoDeposition.Cell.VelocityTarget
public import TetrominoDeposition.Cell.FlatTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.Cell

open Graphical

/-- Two spaces carrying marked clocks of the same density α, in any universes,
have the same line speed for every fixed end and tilt. In particular
`velocity P N (marks ∘ M) 0 = velocity P' N' (marks ∘ M') 0`, since `velocity`
is `lineSpeed · .output` by definition. -/
def VelocityLaw.{u, w} : Prop :=
  ∀ (α : unitInterval)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (M : Ω → Bits)
    (Ω' : Type w) [MeasurableSpace Ω'] (P' : Measure Ω') [IsProbabilityMeasure P']
    (N' : Ω' → Counts) (M' : Ω' → Bits),
    MarkedClocks α P N M → MarkedClocks α P' N' M' →
    ∀ (side : EndFixed) (u : ℝ),
      lineSpeed P N (marks ∘ M) side u = lineSpeed P' N' (marks ∘ M') side u

end TetrominoDeposition.Cell
