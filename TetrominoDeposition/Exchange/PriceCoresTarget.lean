/-
Le Chen. Two core propositions splitting X02 PriceIdentitySupply.
(A) FirstMeetingCount: pathwise first-meeting count of E launches on good clocks.
(B) PriceGeneratorCore: cut-time generator identity in the exact integral form consumed by
  prices_of_price_id_on_law (E:tt-price of L:tt-integrals). Definitions only in
  this file; no proof of the two propositions is claimed here.
-/
module

public import TetrominoDeposition.Exchange.PriceIdentityTarget
public import TetrominoDeposition.Cell.Distinguish

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange.PriceIdentity

open Graphical Cell

/-- The body of PriceSample.insEvent once counts and bits already include the inserted launch. -/
def WinMeetPair (n : Graphical.Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) (z : ℤ)
    (r : Time) (rReal : ℝ) : Prop :=
  PriceSample.posA n b hor l r = z ∧ PriceSample.posJ n b hor l r = z + 1 ∧
    ∃ e : ℚ, (0:ℝ) < (e:ℝ) ∧ ∀ q : ℚ,
      rReal - (e:ℝ) < (q:ℝ) → 0 < (q:ℝ) → (q:ℝ) < rReal →
        PriceSample.posA n b hor l (Real.toNNReal (q:ℝ)) =
          PriceSample.posJ n b hor l (Real.toNNReal (q:ℝ))

/-- Original-launch `WinMeetPair` count for one pair `(z, zIns)` of insertion sites. -/
def origWinCount (n : Graphical.Counts) (b : Bits) (hor : Time) (l : Ordered.Offers)
    (z zIns : ℤ) : ℝ≥0∞ :=
  ∑ k ∈ Finset.range (Cell.fieldOf n b (zIns, true) hor),
    (if WinMeetPair n b hor l z
        (Cell.point (Cell.fieldOf n b) (zIns, true) hor k)
        (((Cell.point (Cell.fieldOf n b) (zIns, true) hor k) : Time) : ℝ)
      then (1:ℝ≥0∞) else 0)

/-- Total original-launch insertion count, summed over all integer sites `z` and the
two insertion sites `zIns = z` and `zIns = z + 1`. -/
def totalWinCount (n : Graphical.Counts) (b : Bits) (hor : Time) (l : Ordered.Offers) : ℝ≥0∞ :=
  ∑' z : ℤ, (origWinCount n b hor l z z + origWinCount n b hor l z (z + 1))

end TetrominoDeposition.Exchange.PriceIdentity

namespace TetrominoDeposition.Exchange

open Graphical Cell
open PriceIdentity (totalWinCount)

/-- Core (A) of X02: on `good` clocks, for all large `n` and allowed lists `l`, the total
original-launch insertion count `totalWinCount` equals `1` when the two rightmost winners meet
by the horizon (`PriceSample.MeetBy`) and `0` otherwise. In the book this count gives
E:tt-meeting. -/
def FirstMeetingCount.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Graphical.Counts) (B : Ω → Bits) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω),
      MarkedClocks α P N B → GoodSet P N B ζ good →
      ∀ᶠ n : ℕ in atTop, ∀ l : Ordered.Offers, l.allowed n (W n) g →
        ∀ ω ∈ good,
          totalWinCount (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal) l =
            (if PriceSample.MeetBy (N ω) (B ω) (((n : ℝ) ^ (1 + ζ)).toNNReal)
                ((n : ℝ) ^ (1 + ζ)) l then (1 : ℝ≥0∞) else 0)

/-- Core (B) of X02: the price integral identity `E:tt-price` for the untruncated price
integral on the physical `priceFamily`, stated at the exact `hcore` form consumed by
`PricesReduce.prices_of_price_id_on_law` to give G02's `FlatSide.Prices` on `priceTable` (only
`j` in the list condition, squares at `j+1` then `j`, horizon `n^(1+ζ)`). -/
def PriceGeneratorCore.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Graphical.Counts) (B : Ω → Bits) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω),
      MarkedClocks α P N B → GoodSet P N B ζ good →
      ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ),
        A ⊆ Finset.Icc (-(n : ℤ)) 0 → A.max' hA = 0 → 0 < j → j ≤ (n : ℤ) →
        (Gaussian.FlatSide.experiment A hA f j).allowed n (W n) g →
        (∫ o, ∫ ω, ((priceFamily N B (α : ℝ) W ζ g good).sample n
            (Gaussian.FlatSide.experiment A hA f j)).price o ω ∂P ∂(priceFamily N B (α : ℝ) W ζ g good).ν n) =
          (1/2 : ℝ) * (
            (∫ ω, (Gaussian.offered A hA f
                (fun i => lineScore (N ω) (marks (B ω)) i
                  (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) -
              lineScore (N ω) (marks (B ω)) (j+1)
                (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂P) -
            (∫ ω, (Gaussian.offered A hA f
                (fun i => lineScore (N ω) (marks (B ω)) i
                  (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) -
              lineScore (N ω) (marks (B ω)) j
                (initialWindow ((n : ℝ) ^ (1+ζ)).toNNReal) .output 0) ^ 2 ∂P))

end TetrominoDeposition.Exchange
