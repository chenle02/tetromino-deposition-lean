/-
Le Chen. The count test on the grid of centres, against any weight which reads
only the clocks outside one larger box. Book, Chapter 16. A lemma of the proof of P:tt-many,
not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsFill
public import TetrominoDeposition.Shells.Count.Bound
public import TetrominoDeposition.Shells.Count.Setup

@[expose] public section
noncomputable section

open Set MeasureTheory Filter
open scoped ENNReal

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells
open Shells.Variables (Scales)

/-- The grid at the radius r: times a r/8 and sites b ⌈W_r⌉. -/
def gridTime (r : ℝ) (a : ℤ × ℤ) : ℝ := a.1 * (r/8)
def gridSite (S : Scales) (r : ℝ) (a : ℤ × ℤ) : ℤ := a.2 * ⌈S.W r⌉

/-- The centre of the count for the grid point (u,y): (u-3r,y), at the scale 6r. -/
def countCentre (S : Scales) (r : ℝ) (a : ℤ × ℤ) : Count.Centre :=
  (gridTime r a - 3*r,(gridSite S r a : ℝ))

/-- The tests G do not depend on the problem. E reads the evidence. The second moment of
the number of successes in a finite part T of the grid is bounded against each weight g
which reads only the clocks outside a box containing all test rectangles of T. -/
def CountSupply.{u} : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (f : Ω → AxisZ) (μ : Measure AxisZ) [IsProbabilityMeasure μ] (S : Scales) (v : ℝ → ℝ),
    S.Physical v → Count.Estimate.{u} P f μ S (v 0) → ∀ C : ℝ, 10 ≤ C →
      ∃ (G : ℝ → Count.Centre → Set AxisZ) (K : ℝ≥0∞), K < ∞ ∧ ∀ᶠ r : ℝ in atTop,
        Count.Tests μ (6*r) (S.W (6*r)) (1/10) (G r) ∧
        ∀ (N : ℝ) (b : Count.Rewards), (∀ᵐ ω ∂P, Count.Reached N (f ω) b) →
          ∃ E : Count.Centre → Set AxisZ,
            (∀ z, MeasurableSet (E z) ∧ ∀ X, RegularAxis X →
              (X ∈ E z ↔ Count.Evidence (v 0) N (6*r) (S.B (6*r)) (S.W (6*r)) C z X b)) ∧
            ∀ (T : Finset (ℤ × ℤ)) (lo hi : ℝ) (F : Set ℤ) (g : AxisZ → ℝ≥0∞),
              (∀ a ∈ T, Count.Room N (6*r) (countCentre S r a)) →
              (∀ a ∈ T, ∀ t i, Count.InBox (6*r) (S.W (6*r)) (countCentre S r a) t i →
                t ∈ Icc lo hi ∧ i ∈ F) →
              Measurable g → OffBox lo hi F g →
              ∫⁻ X, g X * (∑ a ∈ T, (E (countCentre S r a) ∩ G r (countCentre S r a)).indicator
                (fun _ => (1:ℝ≥0∞)) X) ^ 2 ∂μ ≤ K * ∫⁻ X, g X ∂μ

end TetrominoDeposition.Exchange
