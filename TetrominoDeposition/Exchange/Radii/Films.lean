/-
Le Chen. The premise S1 of X08, on films, from S1 on the clock space of X11.
-/
module

public import TetrominoDeposition.Exchange.RadiiTarget
public import TetrominoDeposition.Exchange.OptionsManyTarget
import TetrominoDeposition.Exchange.OptionsFilmPremise

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Exchange.Radii

open Shells

/-- S1 at all parameters, in the form that `ManySupply` asks. -/
theorem films_reads {α : unitInterval} {μ : Measure Clock} [IsProbabilityMeasure μ]
    {N : Clock → Graphical.Counts} {B : Clock → Cell.Bits} (h : Reads α μ N B)
    {S : Variables.Scales} {v : ℝ}
    (hS : ∀ d e p : ℝ, 0 < d → d < e → e < p →
      Variables.Conclusion μ (Cell.stored N B) S v d e p) :
    ∀ (ρ : Measure Cell.Chord.Film) [IsProbabilityMeasure ρ],
      MarkedClocks α ρ Cell.Chord.frames Cell.Chord.flags →
      ∀ d e p : ℝ, 0 < d → d < e → e < p → Variables.Conclusion ρ
        (Cell.stored Cell.Chord.frames Cell.Chord.flags) S v d e p :=
  fun _ _ hρ d e p h1 h2 h3 => clock_films h.clocks h.law h.half hρ (hS d e p h1 h2 h3)

end TetrominoDeposition.Exchange.Radii
