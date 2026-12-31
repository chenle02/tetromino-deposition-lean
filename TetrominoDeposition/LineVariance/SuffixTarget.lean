/-
Le Chen. A1 for T:line-variance, statement only. Backward localization at fixed count,
adapting the forward interval in Chapter 12.
-/
module

public import TetrominoDeposition.Ring.WordAverage

@[expose] public section

set_option autoImplicit false

open MeasureTheory

namespace TetrominoDeposition.LineVariance

open Graphical TetrominoDeposition.Ring

/-- Anchor residues whose four-column footprint meets the lifted interval [l,b]. -/
def anchorBand (L : ℕ) (l b : ℤ) : Finset (ZMod L) :=
  (Finset.Icc (l - 3) b).image (fun i : ℤ => (i : ZMod L))

variable {L : ℕ}

/-- Start at the output lift zero. For a chronological word a :: v, process v
first. Test the two old ends separately, allowing both to move in one step. -/
def suffixInterval : List (Letter L) → ℤ × ℤ
  | [] => (0, 0)
  | a :: v =>
    let (l, b) := suffixInterval v
    (if a.1 ∈ anchorBand L l l then l - 4 else l,
     if a.1 ∈ anchorBand L b b then b + 4 else b)

/-- Count integer sites, including both ends, even after the interval wraps. -/
def inputLength (v : List (Letter L)) : ℕ :=
  (Finset.Icc (suffixInterval v).1 (suffixInterval v).2).card

/-- One set for every inserted mark and every incoming profile. -/
def suffixAnchors (v : List (Letter L)) : Finset (ZMod L) :=
  anchorBand L (suffixInterval v).1 (suffixInterval v).2

/-- Every suffix path ending at zero starts in the interval. Inserting a letter
outside the candidate anchors leaves the output unchanged. Both first moments
use the IID law of the chronological suffix alone. -/
def SuffixLocalization : Prop :=
  ∀ (L : ℕ) [NeZero L], 9 ≤ L →
    (∀ v : List (Letter L),
      (∀ p ∈ Paths v 0, p.2.1 ∈ Set.Icc (suffixInterval v).1 (suffixInterval v).2) ∧
      (∀ a : Letter L, a.1 ∉ suffixAnchors v → ∀ h : Surface L,
        run (a :: v) h 0 = run v h 0) ∧
      1 ≤ (suffixAnchors v).card ∧ (suffixAnchors v).card ≤ L ∧
      (suffixAnchors v).card ≤ inputLength v + 3) ∧
    ∀ (μ : Measure Mark) [IsProbabilityMeasure μ] (k : ℕ),
      avg L μ k (fun v => (inputLength v : ℝ)) ≤ 1 + 32 * (k : ℝ) / (L : ℝ) ∧
      avg L μ k (fun v => ((suffixAnchors v).card : ℝ)) ≤ 4 + 32 * (k : ℝ) / (L : ℝ)

end TetrominoDeposition.LineVariance
