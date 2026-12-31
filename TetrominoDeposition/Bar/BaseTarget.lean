/-
Le Chen. The base total of the upright bar over the horizon: its values at the two ends, its
constancy between the rings, and the mass of its change over the prices. Statements only.
Book, Chapter 20 (E:sh-bar-I) for the model, for the two ends, the translation and the price
integral. One-cell versions, in Exchange/PriceIdentity: `gBot_zero` (UnshiftedMax.lean),
`gBot_hor` (EndValue.lean), `gBot_eq_between` (GBotConst.lean), `gBase_change` and
`gBase_total` (EndLaw.lean). The first three statements hold for every contact. The last two,
which read the scores, are stated for edge-first contact only, as in T:sh-order.
-/
module

public import TetrominoDeposition.Bar.PriceIntTarget
public import TetrominoDeposition.Bar.ScoreTarget

@[expose] public section
noncomputable section

open MeasureTheory
open scoped ENNReal NNReal Classical

namespace TetrominoDeposition.Bar

open Graphical Cell

universe u

/-- The best total of the list when each of its sites is moved one step to the left. -/
def mABotLeft (n : Counts) (m : Marks) (hor : Time) (l : Ordered.Offers) : WithBot ℝ :=
  Finset.univ.sup (fun k : Fin l.size =>
    ((l.offer k : ℝ) : WithBot ℝ) + sMax n m hor (l.site k - 1))

/-- The change of the base total when the cut runs over the horizon. -/
def baseChange (n : Counts) (hor : Time) (l : Ordered.Offers) (bp : ℝ) : ℝ :=
  baseVal n edgeMarks hor hor l bp - baseVal n edgeMarks 0 hor l bp

/-- At the cut zero the shift comes last and changes nothing: the best of the two totals. -/
def BaseAtZero : Prop :=
  ∀ (n : Counts) (m : Marks), good n → ∀ (hor : Time) (l : Ordered.Offers) (bp : ℝ),
    baseBot n m 0 hor l bp = max (mABot n m hor l) (mJBot n m hor l + (bp : WithBot ℝ))

/-- At the cut `hor` the shift comes first: it moves the sites of the list and not the
singleton. -/
def BaseAtHor : Prop :=
  ∀ (n : Counts) (m : Marks), good n → ∀ (hor : Time) (l : Ordered.Offers) (bp : ℝ),
    (∀ k : Fin l.size, l.site k < l.j) →
    baseBot n m hor hor l bp = max (mABotLeft n m hor l) (mJBot n m hor l + (bp : WithBot ℝ))

/-- The base total changes only at the rings of finitely many sites, the same ones for every
price. -/
def BaseSteady : Prop :=
  ∀ (n : Counts) (m : Marks), good n → ∀ (hor : Time) (l : Ordered.Offers), ∃ J : Finset ℤ,
    ∀ s t : Time, s ≤ t → t ≤ hor → (∀ a ∈ J, ∀ v : Time, s < v → v ≤ t → ¬ ring n a v) →
      ∀ bp : ℝ, baseBot n m s hor l bp = baseBot n m t hor l bp

/-- The change over the horizon is a difference of two positive parts of scores. -/
def BaseChangeValue : Prop :=
  ∀ n : Counts, good n → exactDepth n → ∀ (hor : Time) (A : Finset ℤ) (hA : A.Nonempty)
    (f : ℤ → ℝ) (j : ℤ), (∀ i ∈ A, i < j) → ∀ bp : ℝ,
      let S := barScore n hor
      baseChange n hor (Gaussian.FlatSide.experiment A hA f j) bp =
        max (Gaussian.offered A hA f (fun i => S (i - 1)) - S j - bp) 0 -
          max (Gaussian.offered A hA f S - S j - bp) 0

/-- If `Φ` is the mean change at almost every price, and this is not negative, then the integral
of `Φ` is half the difference of the two mean squares. -/
def BaseMass : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] (N : Ω → Counts),
    Clocks P N → ∀ (hor : Time) (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ),
      (∀ i ∈ A, i < j) → ∀ Φ : ℝ → ℝ≥0∞,
      (∀ᵐ bp : ℝ,
        0 ≤ ∫ ω, baseChange (N ω) hor (Gaussian.FlatSide.experiment A hA f j) bp ∂P ∧
        Φ bp = ENNReal.ofReal
          (∫ ω, baseChange (N ω) hor (Gaussian.FlatSide.experiment A hA f j) bp ∂P)) →
      let D := (1/2 : ℝ) * ((∫ ω, barSquare A hA f hor (j+1) (N ω) ∂P) -
        ∫ ω, barSquare A hA f hor j (N ω) ∂P)
      0 ≤ D ∧ ∫⁻ bp, Φ bp = ENNReal.ofReal D

end TetrominoDeposition.Bar
