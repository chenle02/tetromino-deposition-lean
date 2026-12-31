/-
Le Chen. Refreshing a child from a film in moving coordinates. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FilmWinds
public import TetrominoDeposition.Cell.NestedTape

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

/-- The first film supplies the exterior of (a,a+l]. -/
def refreshChild (a l : Time) (v : SlideList) (f g : Film) :=
  refresh a l f (windFilm (undoSlides v) g)

/-- Its coordinate reader, keeping the full clock record. -/
def readChild (a l : Time) (v : SlideList) (f : Film) (x : Catalogue) : Counts × Bits :=
  let r := renewPiece a l (tape f) (windSlides (undoSlides v) x)
  (r.1, fun p => (r.2 p).2)

end Chord

open Chord

/-- A fresh input has the original clock law after unwinding and insertion.
The original child is recovered by winding the actual restarted film. -/
def StripRefresh : Prop :=
  ∀ (α : unitInterval) (ρ : Measure Film) [IsProbabilityMeasure ρ],
    MarkedClocks α ρ frames flags →
    ∀ (a l : Time) (v : SlideList),
      let R := readChild a l v
      let X := refreshChild a l v
      Measurable (Function.uncurry R) ∧ (∀ f, Measurable (R f)) ∧
      MeasurePreserving (Function.uncurry X) (ρ.prod ρ) ρ ∧
      (∀ f g, R f (tape g) = (frames (X f g), flags (X f g))) ∧
      (∀ f, X f (windFilm v (late a f)) = f) ∧
      (∀ f g h, X (X f g) h = X f h) ∧
      ∀ᵐ f ∂ρ, ∀ᵐ g ∂ρ, good (R f (tape g)).1 ∧ exactDepth (R f (tape g)).1

end TetrominoDeposition.Cell
