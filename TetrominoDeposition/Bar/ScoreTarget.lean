/-
Le Chen. The free score of the upright bar: a measurable version, translation, and the mean
squares in the price identity. Statements only. EDGE-FIRST ONLY, as in T:sh-order. Book,
Chapter 20 (E:sh-bar-I) for the model, for the use ("By translation", "finite second
moments"). One-cell versions: `scoreR`, `scoreR_meas`, `scoreR_eq_lineScore`,
`sq_integral_indep_law` (Exchange/PriceIdentity/LawBridge.lean), `lineScore_shift_eq`,
`integral_pair_shift_eq` (SpatialShift.lean), `prices_rhs_sq_integrable` (SqRhs.lean).

What is used unchanged, being for all marks: `score_is_max`, `lineScore_nonneg`, `score_bound`,
`scores_meas`, `scores_eq`, `scores_shift`, `lineScore_ae`, `lineScore_sq_integrable`.
The marks are constant, so a translation acts on the clocks only.
-/
module

public import TetrominoDeposition.Bar.SampleDefs
public import TetrominoDeposition.Cell.ScoreFieldLaw
public import TetrominoDeposition.Gaussian.FlatMixedTarget

@[expose] public section
noncomputable section

open MeasureTheory

namespace TetrominoDeposition.Bar

open Graphical Cell

universe u v

/-- The free score at site `i` and time `r`, read by the measurable reader. -/
def barScore (n : Counts) (r : Time) (i : ℤ) : ℝ :=
  (readScores (n, edgeMarks) i (initialWindow r) .output 0).1

/-- The square of the price identity: the best offer of the list against the site `c`. -/
def barSquare (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (c : ℤ) (n : Counts) : ℝ :=
  (Gaussian.offered A hA f (barScore n r) - barScore n r c) ^ 2

/-- The reader is measurable. On good clocks with finite searches it gives the line score, and
the line score is the best total `sMax`. -/
def BarScoreRead : Prop :=
  (∀ (r : Time) (i : ℤ), Measurable fun n : Counts => barScore n r i) ∧
  ∀ n : Counts, good n → exactDepth n → ∀ (r : Time) (i : ℤ),
    barScore n r i = lineScore n edgeMarks i (initialWindow r) .output 0 ∧
    sMax n edgeMarks r i = ((barScore n r i : ℝ) : WithBot ℝ)

/-- A translation of the clocks translates the score. -/
def BarScoreShift : Prop :=
  ∀ (n : Counts) (d : ℤ), good n → exactDepth n → good (shift d n) → exactDepth (shift d n) →
    ∀ (r : Time) (i : ℤ), barScore (shift d n) r i = barScore n r (i + d)

/-- The clocks have the same law on any two spaces, and after a translation. -/
def BarClockLaw : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts)
    (Ω' : Type v) [MeasurableSpace Ω'] (Q : Measure Ω') [IsProbabilityMeasure Q]
    (N' : Ω' → Counts), Clocks P N → Clocks Q N' →
    ∀ (d : ℤ) (F : Counts → ℝ), Measurable F →
      ∫ ω, F (shift d (N ω)) ∂P = ∫ ω, F (N' ω) ∂Q

/-- The squares of the price identity are measurable in the clocks and integrable. -/
def BarSquareInt : Prop :=
  ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (r : Time) (c : ℤ),
    Measurable (barSquare A hA f r c) ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → Integrable (fun ω => barSquare A hA f r c (N ω)) P

end TetrominoDeposition.Bar
