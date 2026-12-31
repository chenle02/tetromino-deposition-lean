/-
Le Chen. The expected gain from increasing the separation by one. Book, Chapters 13 and 14.
As credited in Chapter 13, the idea of competing sources came from the Hexagon preprint on planar
first-passage percolation contributed by Scott Armstrong.
-/
module

public import TetrominoDeposition.Cell.FiniteReassignmentTarget
public import TetrominoDeposition.Cell.BlockTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

def applyPair (Y : Pair) (w : List Letter) : Pair :=
  w.foldl (fun P z => act P z.1 z.2) Y

/-- Subtract the initial slope at each physical output. -/
def priced (y : ℤ) (u b : ℝ) (w : List Letter) : ℝ :=
  let H := w.foldr readRow (fun j => u * (j:ℝ))
  max (H 0) (H y - u*y + b)

def runPair (y : ℤ) (u b : ℝ) := beginRace y (b-u*y)

/-- Evaluate the same clipped letters as the enlarged search. -/
def gain (y : ℤ) (u b : ℝ) (d : ℤ) (L : ℕ) (w : List Launch) : ℝ :=
  priced (y+1) u b (moved d L (runPair y u b) w) - priced y u b (keepOrdinary w)

/-- The qth box has ordinary sites −q through q. The extra site is q+1. -/
def boxGain (y : ℤ) (u b : ℝ) (t : Time) (q : ℕ) (n : Counts) (B : Bits) : ℝ :=
  gain y u b (-q : ℤ) (2*q+2) (supplied (-q : ℤ) (2*q+2) n B t)

variable {Ω : Type*} [MeasurableSpace Ω]

def diffScore (N : Ω → Counts) (B : Ω → Bits) (t : Time) (y : ℤ) (u : ℝ) (ω : Ω) :=
  scoreFromZero N (marks ∘ B) .output u 0 t ω - scoreFromZero N (marks ∘ B) .output u y t ω

def hinge (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits) (t : Time) (y : ℤ) (u b : ℝ) :=
  ∫ ω, max (diffScore N B t y u ω - b) 0 ∂P

end Competition

open Competition

/-- Comparison for arbitrary finite words, then the limiting mean
gain at every real price. All durations and slopes are physical. -/
def PriceGain.{v} : Prop :=
  ∀ y : ℤ, 1 ≤ y → ∀ u b : ℝ,
    (∀ (d : ℤ) (L : ℕ) [NeZero L] (w : List Launch),
      let p := runPair y u b
      let r := w.foldl (boxSend d L) p
      r.original = applyPair p.original (keepOrdinary w) ∧
      r.enlarged = applyPair p.enlarged (Competition.moved d L p w) ∧
      Dominates r ∧ 0 ≤ gain y u b d L w) ∧
    ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
      [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
      MarkedClocks α P N B → ∀ t : Time,
        let U := hinge P N B t
        let X := diffScore N B t y u
        let D := fun q ω => boxGain y u b t q (N ω) (B ω)
        Integrable X P ∧ (∫ ω, X ω ∂P) = 0 ∧
        (∀ q, Integrable (D q) P ∧ ∀ ω, 0 ≤ D q ω) ∧
        Tendsto (fun q => ∫ ω, D q ω ∂P) atTop (nhds (U (y+1) u b - U y u b)) ∧
        U y u b ≤ U (y+1) u b ∧ 2 * U y u 0 = ∫ ω, |X ω| ∂P

end TetrominoDeposition.Cell
