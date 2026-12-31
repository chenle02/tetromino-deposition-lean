/-
Le Chen. Integer prices and moments of flat spatial differences. Book, Chapters 13 and 15. For the
underlying price comparison, Chapter 13 credits the Hexagon preprint contributed by Scott
Armstrong.
-/
module

public import TetrominoDeposition.Cell.PriceGainTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Competition

/-- Second difference of x ↦ x^m on the integer lattice. -/
def curvature (m : ℕ) (a : ℤ) : ℝ :=
  ((a:ℝ)+1)^m - 2*(a:ℝ)^m + ((a:ℝ)-1)^m

variable {Ω : Type*} [MeasurableSpace Ω]

def tieCost (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits)
    (t : Time) (y a : ℤ) : ℝ :=
  hinge P N B t (y+1) 0 a - hinge P N B t y 0 a

def flatMoment (P : Measure Ω) (N : Ω → Counts) (B : Ω → Bits)
    (t : Time) (y : ℤ) (m : ℕ) : ℝ :=
  ∫ ω, diffScore N B t y 0 ω ^ m ∂P

end Competition

open Competition

/-- Physical time on the line, flat start. The sum indexed by all
integer prices converges absolutely, including with the indicated
second-difference weights. -/
def PriceMoments.{v} : Prop :=
  (∀ m : ℕ, Even m → 2 ≤ m → ∀ a : ℤ,
    0 ≤ curvature m a ∧
    curvature m a ≤ (m:ℝ) * (m-1 : ℝ) * (1+|(a:ℝ)|)^(m-2)) ∧
  ∀ (α : unitInterval) (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (N : Ω → Counts) (B : Ω → Bits),
    MarkedClocks α P N B → ∀ (t : Time) (y : ℤ), 1 ≤ y →
      let X := diffScore N B t y 0
      let A := flatMoment P N B t
      let D := tieCost P N B t y
      (∀ᵐ ω ∂P, ∃ x : ℤ, X ω = (x:ℝ)) ∧
      (∀ k : ℕ, Integrable (fun ω => X ω ^ k) P) ∧
      (∀ a, 0 ≤ D a) ∧
      HasSum D ((A (y+1) 2 - A y 2)/2) ∧
      ∀ m : ℕ, Even m → 2 ≤ m →
        HasSum (fun a => curvature m a * D a) (A (y+1) m - A y m)

end TetrominoDeposition.Cell
