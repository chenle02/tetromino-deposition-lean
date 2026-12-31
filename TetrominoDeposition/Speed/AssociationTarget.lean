/-
Le Chen. Positive association of the scores at two slopes, in the form used for nearby slopes
inside an affine interval of the speed. Book, Chapter 14 (the proof of
L:power-affine-paths).
-/
module

public import TetrominoDeposition.Cell.ConcentrationTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Speed

open Graphical Cell

/-- The incoming scores X and Y at slopes u + θ and u − θ, output at the same
site z and over the same window (0,t], are positively associated in the form
the book uses: X and Y are integrable, and for every level c the mean of Y over the
event {c < X} is at least P(c < X) times the mean of Y. Line, one cell,
physical time and slope, one fixed positive fraction. -/
def ScoreAssociation.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α : ℝ) →
    ∀ (S : Type v) [MeasurableSpace S] (P : Measure S) [IsProbabilityMeasure P]
      (N : S → Counts) (B : S → Bits), MarkedClocks α P N B →
    ∀ (u θ : ℝ) (z : ℤ) (t : Time) (c : ℝ),
      let X := scoreFromZero N (marks ∘ B) .output (u + θ) z t
      let Y := scoreFromZero N (marks ∘ B) .output (u - θ) z t
      Integrable X P ∧ Integrable Y P ∧
      P.real {ω | c < X ω} * (∫ ω, Y ω ∂P) ≤ ∫ ω in {ω | c < X ω}, Y ω ∂P

end TetrominoDeposition.Speed
