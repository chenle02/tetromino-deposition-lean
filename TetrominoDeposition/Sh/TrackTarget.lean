/-
Le Chen. P:sh-chord, one strict chord, step 2, first part: tracking on fresh intervals, for
the marks of a jar and a tilt centred at m. Statement only. Book, Chapter 20, for the first
part of L:power-prescribed (Chapter 14). For the single cell: `Cell.FreshTracking`. Physical
units.
-/
module

public import TetrominoDeposition.Sh.SlopesTarget
public import TetrominoDeposition.Cell.FreshTrackingTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Sh.Link

open Graphical Cell Cell.Chord

variable {Ω : Type*} [MeasurableSpace Ω]

/-- The error of the score of duration t with the output z, at the tilt m + w. -/
def markError (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (m : ℝ) (t : Time) (w : ℝ)
    (z : ℤ) (ω : Ω) : ℝ :=
  scoreFromZero N B .output (m+w) z t ω - (t:ℝ) * velocity P N B (m+w)

/-- The constants K for which the envelope bounds every such error with |w| < a. -/
def markUsable (P : Measure Ω) (N : Ω → Counts) (B : Ω → Marks) (m : ℝ) (H : TailParameters)
    (a q : ℝ) : Set ℝ :=
  {k : ℝ | 1 ≤ k ∧ ∀ t : Time, 1 ≤ (t:ℝ) → ∀ w : ℝ, |w| < a → ∀ z : ℤ,
    admits P (markError P N B m t w z) { H with K := k } (centred (velocity P N B) m) a w t q}

/-- Delivery from an acceptable site z at the cut t to y, where a piece from z to y with the
weight k counts k + m(z - y). -/
def tiltDelivers (n : Counts) (b : Marks) (m : ℝ) (t l : Time) (y : ℤ) (A : ℤ → Prop)
    (V : ℤ → ℝ) (c : ℝ) : Prop :=
  ∃ z : ℤ, A z ∧ ∃ k ∈ weightsAt n b t l z y, c ≤ (k:ℝ) + m*((z:ℝ)-y) + V z

/-- **Step 2, first part.** `Cell.FreshTracking` for any marks with interacting mass and any
centre m. The speed need not be even. -/
def MarkTracking.{w} : Prop :=
  ∀ (μ : Measure Mark) [IsProbabilityMeasure μ], 0 < chordClock μ →
    ∀ (Ω : Type w) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts) (B : Ω → Marks), Inputs μ P N B →
      ∀ m : ℝ, let v := centred (velocity P N B) m
      ∀ H : TailParameters, H.Valid → H.τ+H.ε ≤ 1 → 1/8 ≤ piecePower H →
        ∀ a q : ℝ, 8 ≤ q → H.K ∈ markUsable P N B m H a q →
          ∀ (s : Time) (w e E : ℝ) (x y : ℤ),
            |w| < a → 0 < e → 0 ≤ E → tiltLoss v a s ((x:ℝ)-y) w ≤ E →
            ∀ j : ℕ, 1000 ≤ (trackTime s j : ℝ) →
              let t := trackTime s j
              let A := atBudget v a w e E s x
              let V := remainingValue v a e s x
              let F := {ω | ¬ tiltDelivers (N ω) (B ω) m t s y (A t) (V t) (V s y)}
              NullMeasurableSet F P ∧
                P.real F ≤ 4000*(pieceBound H v a w s e E)^q

end TetrominoDeposition.Sh.Link
