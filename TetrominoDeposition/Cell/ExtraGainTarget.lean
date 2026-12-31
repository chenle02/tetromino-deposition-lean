/-
Le Chen. Two extra launches following a shared optimum. Book, Chapters 13, 14 and 15. Chapter 13 of
the book credits the Hexagon preprint contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FirstSharedTarget
public import TetrominoDeposition.Cell.PriceGainTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

/-- Read the ordinary launches of a suffix against the initial tilt. -/
def suffixHeight (u : ℝ) (v : List Launch) : Profile ℝ :=
  (keepOrdinary v).foldr readRow (fun j => u*(j:ℝ))

/-- An extra launch followed by a sticky extra, before either boundary
site next launches. Other launches can be interleaved. -/
def room (k : ℤ) (v : List Launch) : Prop :=
  ∃ A B C : List Launch, ∃ e : Bool,
    v = A ++ (none,e) :: (B ++ (none,true) :: C) ∧
    ∀ z ∈ A ++ B, z.1 ≠ some k ∧ z.1 ≠ some (k+1)

end Competition

open Competition

/-- Physical scores, unrestricted vacancy rule on a finite input.
Use flat start at a tie or nonnegative slope at a strict gap. -/
def ExtraGain : Prop :=
  ∀ (y : ℤ), 1 ≤ y → ∀ (u b : ℝ) (w : List Launch) (i : ℤ) (e : Bool) (v : List Launch),
    let W := w ++ (some i,e) :: v
    let p := w.foldl send (runPair y u b)
    let q := send p (some i,e)
    let h := suffixHeight u v
    let H := suffixHeight u W
    let x := H 0
    let r := H y - u*y + b
    0 ≤ u → x ≤ r → r < x+1 → (x = r → u = 0) →
    ¬ shared p.original (readRow (i,e) h) x r →
    shared q.original h x r →
    room q.cut v →
    priced y u b (keepOrdinary W) = r ∧
    x + 1 ≤ priced (y+1) u b (lineWord (runPair y u b) W)

end TetrominoDeposition.Cell
