/-
Le Chen. Statement only. One extra ring after the two selected paths
have met, for the square anchors. Book, Chapter 20, with the lists of L:jar-spacing. The
one-cell models are Cell.WindowGain and Cell.GridGain, which need two extra rings. As credited in
Chapter 13, the idea of competing sources came from the Hexagon preprint on planar first-passage
percolation contributed by Scott Armstrong.
-/
module
public import TetrominoDeposition.Sh.AnchorMeetingTarget
public import TetrominoDeposition.Sh.MoveGainTarget
@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Sh

open Graphical Cell

universe u

/-- The selected paths from 0 and n have one input at time zero, and
the priced score Y_n + b leads X by a positive amount below 1/2. -/
def meetingWindow (v : ℝ) (t : Time) (n : ℕ) (b : ℝ) (c : Counts) : Prop :=
  anchorAncestor v 0 t c 0 = anchorAncestor v 0 t c n ∧
    let x := score 1 c full 0 (initialWindow t) .output v
    let r := score 1 c full n (initialWindow t) .output v + b
    x < r ∧ r < x + 1 / 2

/-- **L6 of the first inequality in E1.** The set G of good lists
depends only on the age. It is chosen before the clocks, the slope,
the distance and the price, so the bound can be integrated in b. -/
def AnchorRingGain : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ t : Time, 2 ≤ t → ∃ G : Set Counts,
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N →
      NullMeasurableSet {ω | N ω ∈ G} P ∧ P.real {ω | N ω ∉ G} ≤ C / (t : ℝ) ^ 2 ∧
      ∀ v : ℝ, 0 ≤ v → ∀ n : ℕ, 1 ≤ n → ∀ b : ℝ,
        let U := tiltedHinge P N t v
        let E := {ω | N ω ∈ G ∧ meetingWindow v t n b (N ω)}
        NullMeasurableSet E P ∧
          c / Real.log (2 + (t : ℝ)) * P.real E ≤ U (n+1) b - U n b

end TetrominoDeposition.Sh
