/-
Le Chen. Square integrable ramp sections on the moving child. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.StripRefreshTarget
public import TetrominoDeposition.Cell.MedianRampsTarget
public import TetrominoDeposition.Cell.ScoreReader

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- One measurable version of the ramp, chosen on all records. -/
def rampReader (T : Time) (u : ℝ) (side : Bool) (m z q : ℝ) (r : Counts × Bits) :=
  rampTail side m z q (readScores (r.1,marks r.2) 0 (initialWindow T) .output u).1

end Chord

open Chord

/-- The same reader works on the full film and for every choice of child.
The score identity on a section is tested on the film itself. -/
def StripRamp : Prop :=
  ∀ (T : Time) (u : ℝ) (side : Bool) (m z q : ℝ),
    let Φ := rampReader T u side m z q
    Measurable Φ ∧
    (∀ r : Counts × Bits, good r.1 → exactDepth r.1 →
      Φ r = rampTail side m z q (recordScore T u (r.1,marks r.2))) ∧
    ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
      MarkedClocks α ρ frames flags →
      let μ := ρ.map tape
      let Y := fun f => Φ (frames f,flags f)
      MemLp Y 2 ρ ∧
      ∀ (a l : Time) (v : SlideList),
        let R := readChild a l v
        let G := fun f x => Φ (R f x)
        Measurable (Function.uncurry G) ∧ (∀ f, Measurable (G f)) ∧
        MemLp (Function.uncurry G) 2 (ρ.prod μ) ∧
        (∀ f g, G f (tape g) = Y (refreshChild a l v f g)) ∧
        (∀ f, G f (tape (windFilm v (late a f))) = Y f) ∧
        (∀ᵐ f ∂ρ, MemLp (G f) 2 μ ∧
          ∀ᵐ g ∂ρ, G f (tape g) = rampTail side m z q
            (recordScore T u ((R f (tape g)).1,marks (R f (tape g)).2)))

end TetrominoDeposition.Cell
