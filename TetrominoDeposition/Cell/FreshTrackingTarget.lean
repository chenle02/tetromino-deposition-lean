/-
Le Chen. Tracking from a fixed terminal through successive fresh intervals. Book, Chapter 14.
Physical units.
-/
module

public import TetrominoDeposition.Cell.ScaleTrackingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

def trackTime (s : Time) (i : ℕ) : Time := (1-share).toNNReal^i*s

def atBudget (v : ℝ → ℝ) (a w e E : ℝ) (s : Time) (x : ℤ) (l : Time) (z : ℤ) :=
  tiltLoss v a l ((x:ℝ)-z) w + 56*pieceTolerance s e l ≤ E+56*e

def remainingValue (v : ℝ → ℝ) (a e : ℝ) (s : Time) (x : ℤ) (l : Time) (z : ℤ) :=
  bestValue v a l ((x:ℝ)-z) - 52*pieceTolerance s e l

/-- At the cut t, deliver to y from some acceptable site z. -/
def delivers (n : Counts) (b : Marks) (t l : Time) (y : ℤ)
    (A : ℤ → Prop) (V : ℤ → ℝ) (c : ℝ) :=
  ∃ z : ℤ, A z ∧ ∃ k ∈ weightsAt n b t l z y, c ≤ (k:ℝ) + V z

end Chord

open Chord

/-- First part of L:power-prescribed. Conditional on the usable
envelope supplied for the least constant by ScoreEnvelope. The
endpoint at time t remains free within the required budget. -/
def FreshTracking.{v} : Prop :=
  ∀ α : unitInterval, 0 < (α:ℝ) →
    ∀ (Ω : Type v) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (M : Ω → Bits), MarkedClocks α P N M →
      let v := velocity P N (marks ∘ M)
      ∀ H : TailParameters, H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H →
        ∀ a q : ℝ, 8 ≤ q → H.K ∈ usable P N M H a q →
          ∀ (s : Time) (w e E : ℝ) (x y : ℤ),
            |w| < a → 0 < e → 0 ≤ E → tiltLoss v a s ((x:ℝ)-y) w ≤ E →
            ∀ j : ℕ, 1000 ≤ (trackTime s j : ℝ) →
              let t := trackTime s j
              let A := atBudget v a w e E s x
              let V := remainingValue v a e s x
              let F := {ω | ¬ delivers (N ω) (marks (M ω)) t s y (A t) (V t) (V s y)}
              NullMeasurableSet F P ∧
                P.real F ≤ 4000*(pieceBound H v a w s e E)^q

end TetrominoDeposition.Cell
