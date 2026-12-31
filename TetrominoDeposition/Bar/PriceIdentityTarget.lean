/-
Le Chen. The two identities of P:sh-bar-price for the upright bar: the price integral and the
probability of a meeting. Statements only; they are the aim of the port. EDGE-FIRST ONLY, as
in T:sh-order. Book, Chapter 20 (E:sh-bar-I) for the model, for the proposition. One-cell
versions: `PriceGeneratorCore` (Exchange/PriceCoresTarget.lean) and the second clause of
`PriceIdentitySupply` (Exchange/PriceIdentityTarget.lean).

`Δ⁻` is the difference with the list shifted one site left. By translation of the clocks its
law is that of the list against the singleton at `j + 1`, the form used here and in the
one-cell version. The third part of P:sh-bar-price, at a fixed price, is not stated here.
-/
module

public import TetrominoDeposition.Bar.SampleDefs
public import TetrominoDeposition.Exchange.PriceIdentityTarget

@[expose] public section
noncomputable section

open MeasureTheory Filter
open scoped Classical

namespace TetrominoDeposition.Bar

open Graphical Cell

universe u

/-- The integral of the prices is half the difference of the two mean squares. -/
def BarPriceIdentity : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω),
    Clocks P N → Exchange.GoodSet P N (fun _ _ => true) ζ good →
    let F := barFamily N W ζ g good
    ∀ᶠ n : ℕ in atTop, ∀ (A : Finset ℤ) (hA : A.Nonempty) (f : ℤ → ℝ) (j : ℤ),
      A ⊆ Finset.Icc (-(n : ℤ)) 0 → A.max' hA = 0 → 0 < j → j ≤ (n : ℤ) →
      (Gaussian.FlatSide.experiment A hA f j).allowed n (W n) g →
      let S := fun ω i =>
        scoreFromZero N (fun _ => edgeMarks) .output 0 i ((n : ℝ) ^ (1+ζ)).toNNReal ω
      let L := fun ω => Gaussian.offered A hA f (S ω)
      ∫ o, ∫ ω, (F.sample n (Gaussian.FlatSide.experiment A hA f j)).price o ω ∂P ∂F.ν n =
        (1/2 : ℝ) * ((∫ ω, (L ω - S ω (j+1)) ^ 2 ∂P) - ∫ ω, (L ω - S ω j) ^ 2 ∂P)

/-- The integral of the two insertions is the probability that the winners meet. -/
def BarMeetingIdentity : Prop :=
  ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Counts) (W : ℕ → ℝ) (ζ g : ℝ) (good : Set Ω),
    Clocks P N → Exchange.GoodSet P N (fun _ _ => true) ζ good →
    (barFamily N W ζ g good).MeetingIdentity P

end TetrominoDeposition.Bar
