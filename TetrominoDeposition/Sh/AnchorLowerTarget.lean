/-
Le Chen. T:sh-order. Removing the logarithm for square anchors, C2 of P:sh-contacts.
Book, Chapter 20, proof. Statement only.
-/
module

public import TetrominoDeposition.Sh.AnchorGrowthTarget
public import TetrominoDeposition.Cell.PriceMomentsTarget

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory ProbabilityTheory Set

namespace TetrominoDeposition.Sh

open Graphical

universe u

variable {Ω : Type*}

/-- X_n in anchor units, with the price attached to the source on the right. -/
def anchorDiff (N : Ω → Counts) (t : Time) (n : ℕ) (ω : Ω) : ℝ :=
  anchorScore N t 0 0 ω - anchorScore N t 0 n ω

/-- The physical height H_t(0) from flat data. -/
def anchorColumn (N : Ω → Counts) (t : Time) (ω : Ω) : ℝ :=
  2 * max (anchorScore N t 0 (-1) ω) (anchorScore N t 0 0 ω)

/-- Two separate flat optima can meet by backward age t/2. From their
common site z at the cut they can take the same word to the free end x.
A ring at the cut belongs to this common word. -/
def anchorMeet (N : Ω → Counts) (t : Time) (n : ℕ) (ω : Ω) : Prop :=
  let r := t / 2
  ∃ (z x : ℤ) (past left right : List ℤ) (v l b : ℝ),
    moves 1 (N ω) full 0 z (Ioc 0 r) past x v ∧
    moves 1 (N ω) full r 0 (Ioc r t) left z l ∧
    moves 1 (N ω) full r n (Ioc r t) right z b ∧
    v + l = anchorScore N t 0 0 ω ∧ v + b = anchorScore N t 0 n ω

variable [MeasurableSpace Ω]

/-- U_n(a) for an integer price. -/
def anchorHinge (P : Measure Ω) (N : Ω → Counts) (t : Time) (n : ℕ) (a : ℤ) : ℝ :=
  ∫ ω, max (anchorDiff N t n ω - a) 0 ∂P

def anchorPriceGain (P : Measure Ω) (N : Ω → Counts) (t : Time) (n : ℕ) (a : ℤ) : ℝ :=
  anchorHinge P N t (n + 1) a - anchorHinge P N t n a

/-- A_n is half the second moment of the difference. -/
def anchorHalfMoment (P : Measure Ω) (N : Ω → Counts) (t : Time) (n : ℕ) : ℝ :=
  (∫ ω, anchorDiff N t n ω ^ 2 ∂P) / 2

/-- Nonnegative gains and the sum over all prices in Chapter 20. The difference is centred and
integer valued almost surely. -/
def AnchorPriceIdentity : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
      let X := anchorDiff N t n
      let D := anchorPriceGain P N t n
      let A := anchorHalfMoment P N t
      MemLp X 2 P ∧ (∫ ω, X ω ∂P) = 0 ∧ (∀ᵐ ω ∂P, ∃ a : ℤ, X ω = (a : ℝ)) ∧
      (∀ a, 0 ≤ D a) ∧ HasSum D (A (n + 1) - A n)

/-- E:sh-contacts-4, first line. The constant depends only on ε.
The summation includes arbitrary infinite subsets of integer prices. -/
def AnchorPriceLower : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n → ∀ S : Set ℤ,
        let E := {ω | anchorMeet N t n ω ∧ ∃ a ∈ S, anchorDiff N t n ω = (a : ℝ)}
        let D := anchorPriceGain P N t n
        NullMeasurableSet E P ∧ Summable (fun a : S => D a) ∧
          c * (P.real E - ε) ≤ ∑' a : S, D a

/-- E:sh-contacts-4, second line, and E:sh-contacts-5. The same absolute
constant works in the range of n, the increment and all three lower bounds. -/
def AnchorVarianceLower : Prop :=
  ∃ (c : ℝ) (t₀ : Time), 0 < c ∧ 2 ≤ t₀ ∧
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Counts), Clocks P N → ∀ t : Time, t₀ ≤ t →
        let L := anchorMad P N t 0
        let A := anchorHalfMoment P N t
        let F := anchorScore N t 0 0
        let H := anchorColumn N t
        (∀ n : ℕ, 1 ≤ n → (n : ℝ) ≤ c * t / (1 + L) ^ 2 → c ≤ A (n + 1) - A n) ∧
        c * (t : ℝ) ^ (1 / 4 : ℝ) ≤ L ∧
        MemLp F 2 P ∧ c * √(t : ℝ) ≤ variance F P ∧
        MemLp H 2 P ∧ c * √(t : ℝ) ≤ variance H P

/-- **C2 of P:sh-contacts** for the supported square. -/
def AnchorLower : Prop :=
  AnchorPriceIdentity.{u} ∧ AnchorPriceLower.{u} ∧ AnchorVarianceLower.{u}

end TetrominoDeposition.Sh
