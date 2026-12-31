/-
Le Chen. The insertion formula on the clocks of the upright bar, and a measurable test for a
meeting at a random time. Statements only. EDGE-FIRST ONLY, as in T:sh-order. Book, Chapter 20
(E:sh-bar-I) for the model, for the meeting identity, for its proof: the meeting ring is
counted by Poisson insertion. One-cell versions: `Cell.insertion` (Cell/InsertTarget.lean)
with one mark, and `exists_field_test` (Exchange/PriceIdentity). The sum here runs over the
rings themselves. With `FirstMeeting` and `BarRegular` these two give `BarMeetingIdentity`.
-/
module

public import TetrominoDeposition.Bar.SampleDefs
public import TetrominoDeposition.Ages.InsertRing

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell
open Ages.Insert (addRing)

universe u

/-- Summing a test over the rings of the site `a` by the time `hor` is, in the mean, the same as
adding one ring at `a` at each time. The test sees the clocks with that ring. -/
def RingInsertion : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (a : ℤ) (hor : Time),
      (Measurable fun p : Time × Counts => addRing a p.1 p.2) ∧
      ∀ F : Counts × Time → ℝ≥0∞, Measurable F →
        let S := fun ω => ∑' v : {v : Time // v ≤ hor ∧ ring (N ω) a v}, F (N ω, v)
        AEMeasurable S P ∧
        ∫⁻ ω, S ω ∂P =
          ∫⁻ t in Ioo (0 : ℝ) (hor : ℝ), ∫⁻ ω, F (addRing a t.toNNReal (N ω), t.toNNReal) ∂P

/-- On good clocks the event that the winners meet at time `r` is read by one measurable set of
clocks and times. -/
def MeetTest : Prop :=
  ∀ (hor : Time) (l : Ordered.Offers) (z : ℤ), ∃ E : Set (Counts × Time), MeasurableSet E ∧
    ∀ n : Counts, good n → ∀ r : Time, 0 < r → r ≤ hor →
      ((n, r) ∈ E ↔ WinMeetPair n edgeMarks hor l z r r)

end TetrominoDeposition.Bar
