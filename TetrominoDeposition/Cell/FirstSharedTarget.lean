/-
Le Chen. First shared maximizing site in two backward searches. Book, Chapters 13, 14 and 15.
The comparison follows an idea that Chapter 13 credits to the Hexagon preprint contributed by Scott
Armstrong. -/
module

public import TetrominoDeposition.Cell.WordDualityTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

/-- Read a real reward at the current end of each backward prefix.
Each source attains its own maximum at the same site. -/
def sharedAt (Y : Pair) (h : Profile ℝ) (x r : ℝ) (j : ℤ) : Prop :=
  Y.left j + (h j : Value) = (x : Value) ∧
  Y.right j + (h j : Value) = (r : Value)

def shared (Y : Pair) (h : Profile ℝ) (x r : ℝ) : Prop :=
  ∃ j, sharedAt Y h x r j

/-- A single launch viewed at the first shared optimum. -/
def contact (p : Race) (i : ℤ) (e : Bool) (h : Profile ℝ) (x δ : ℝ) : Prop :=
  let k := p.cut
  let j := 2*k+1-i
  let q := send p (some i,e)
  e = true ∧ (i = k ∨ i = k+1) ∧
  sharedAt q.original h x (x+δ) j ∧
  ∃ s : ℝ, x = s + h j ∧
    score p.original k = (s:Value) ∧ score p.original (k+1) = ((s+δ:ℝ):Value) ∧
    (δ = 0 → q.cut = j ∧ (s:Value) ≤ q.enlarged.right (j+1)) ∧
    (0 < δ → q.cut = j-1 ∧ (s:Value) ≤ q.enlarged.left j)

end Competition

open Competition

/-- Local form of the first change. The two maxima differ by δ.
A tie and a strict gap smaller than one require different vacancies.
The reward h is arbitrary and can include the whole remaining word. -/
def FirstShared : Prop :=
  ∀ (y : ℤ), 1 ≤ y → ∀ (a : ℝ) (w : List Launch)
    (i : ℤ) (e : Bool) (h : Profile ℝ) (x δ : ℝ),
    let p := w.foldl send (beginRace y a)
    let H := readRow (i,e) h
    0 ≤ δ → δ < 1 →
    evaluates p.original.left H x →
    evaluates p.original.right H (x+δ) →
    ¬ shared p.original H x (x+δ) →
    shared (act p.original i e) h x (x+δ) →
    contact p i e h x δ

end TetrominoDeposition.Cell
