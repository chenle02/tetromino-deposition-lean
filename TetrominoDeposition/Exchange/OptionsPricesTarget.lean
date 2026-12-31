/-
Le Chen. The prices of the failure test: the best arrival on the first face
plus the best free continuation from the second. Book, Chapter 16. A lemma of the proof of
P:tt-many, not a statement.
-/
module

public import TetrominoDeposition.Exchange.OptionsFaces
public import TetrominoDeposition.Exchange.OptionsFill

@[expose] public section
noncomputable section

open Set MeasureTheory

namespace TetrominoDeposition.Exchange

open Cell (AxisZ)
open Shells

/-- No reward beside the offers. -/
def free : Count.Face := fun _ => ((0:ℝ) : WithBot ℝ)

/-- Paths of the count on [0,N] up to the face at lo, with the site i there. -/
def Into (X : AxisZ) (lo : ℝ) (i : ℤ) (p : History) : Prop :=
  p.Across X none (before 0) (before lo) ∧ p.finish = i

/-- Paths from the face at hi to the end, with the site k at hi. -/
def OutOf (X : AxisZ) (N hi : ℝ) (k : ℤ) (p : History) : Prop :=
  p.Across X none (after hi) (after N) ∧ p.start = k

/-- For one list of offers: a price of each pair of sites which is measurable, does not
read the times from lo to hi, and is the sum of the two maxima at regular systems. -/
def PriceSupply : Prop :=
  ∀ (l : Ordered.Offers) (N lo hi : ℝ), 0 ≤ lo → lo ≤ hi → hi ≤ N →
    ∃ f : AxisZ → ℤ → ℤ → WithBot ℝ,
      (∀ (c : ℝ) i k, MeasurableSet {X | (c : WithBot ℝ) ≤ f X i k}) ∧
      OffBox lo hi univ f ∧
      ∀ X, RegularAxis X → FiniteSearch X → ∀ i k, ∃ A Z : WithBot ℝ,
        Maximum (Into X lo i) (Faces (arrive l) free) A ∧
        Maximum (OutOf X N hi k) (Faces free free) Z ∧ f X i k = A + Z

end TetrominoDeposition.Exchange
