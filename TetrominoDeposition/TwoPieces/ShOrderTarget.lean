/- Le Chen. T:sh-order: a supported square and an upright bar. Book, Chapters 1 and 20. Statement
only. Pieces, clocks and the graphical solution are those of Graphical.Target; the two contact
rules are written as in the book. The statement has no unproved input. -/
module

public import TetrominoDeposition.Graphical.Rules
public import Mathlib.Probability.Moments.Variance

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory

namespace TetrominoDeposition.TwoPieces

open Graphical

universe u

/-- The supported square: catalogue shape 10, contact S. -/
def squareMark : Mark := (10, false)

/-- The upright four-cell bar: catalogue shape 1, contact E (edge-first). -/
def barMark : Mark := (1, true)

/-- A launch at anchor i raises columns i and i+1 to max(H(i), H(i+1)) + 2.
The profile is read relative to the anchor, before the launch. -/
def squareRule : Rule ℕ := fun _ _ v => max (v 0) (v 1) + 2

/-- A launch at anchor i gives column i the height
max(H(i) + 4, H(i−1) + 3, H(i+1) + 3). -/
def barRule : Rule ℕ := fun _ _ v => max (v 0 + 4) (max (v (-1) + 3) (v 1 + 3))

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Flat start for one piece with deterministic constant marks. Each height
is a measurable function of the counts stopped at its time. On one
full-probability event the path solves the rule from the flat surface at
time zero and is the only solution, with no measurability restriction on
competitors. All other columns keep their heights (`Solution`). -/
def PieceFlatSolution (rule : Rule ℕ) (g : Mark) (P : Measure Ω) (N : Ω → Counts)
    (H : Ω → Time → Profile ℕ) : Prop :=
  (∀ (t : Time) (x : ℤ), ∃ read : Counts → ℕ, Measurable read ∧
    ∀ ω, H ω t x = read (stopped (N ω) (fun _ => g) t).1) ∧
  ∀ᵐ ω ∂P, Solution rule (N ω) (fun _ => g) 0 0 (H ω) ∧
    ∀ H' : Time → Profile ℕ, Solution rule (N ω) (fun _ => g) 0 0 H' → H' = H ω

/-- One model of T:sh-order. The constants come before the clock space.
Rate-one clocks exist, every realization carries a flat solution, and every
flat solution has variance of order t^(2/3) at site 0 for real t ≥ t₀. -/
def VarianceOrder (rule : Rule ℕ) (g : Mark) : Prop :=
  ∃ c C t₀ : ℝ, 0 < c ∧ c ≤ C ∧ 1 ≤ t₀ ∧
    (∃ (S : Type u) (_ : MeasurableSpace S) (P : Measure S),
      IsProbabilityMeasure P ∧ ∃ N : S → Counts, Clocks P N) ∧
    ∀ (S : Type u) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts), Clocks P N →
      (∃ H, PieceFlatSolution rule g P N H) ∧
      ∀ H, PieceFlatSolution rule g P N H → ∀ t : ℝ, t₀ ≤ t →
        let Y := fun ω => (H ω t.toNNReal 0 : ℝ)
        MemLp Y 2 P ∧ c * t ^ (2/3 : ℝ) ≤ variance Y P ∧
          variance Y P ≤ C * t ^ (2/3 : ℝ)

/-- T:sh-order: both models, each with its own constants. -/
def ShOrder : Prop :=
  VarianceOrder.{u} squareRule squareMark ∧ VarianceOrder.{u} barRule barMark

end TetrominoDeposition.TwoPieces
