/-
Le Chen. The price and meeting integrals on the physical family. Book, Chapter 16
(L:tt-integrals, E:tt-price, E:tt-meeting); G02 FlatSide.Prices at the one physical table.
-/
module

public import TetrominoDeposition.Exchange.PriceTableTarget
public import TetrominoDeposition.Gaussian.FlatMixedTarget
public import TetrominoDeposition.Cell.FlatIncrementsTarget

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set
open scoped Classical

namespace TetrominoDeposition.Exchange

open Graphical Cell

/-- X02. From the flat-moment and increment inputs (F01 and F04) of fraction `α`, the physical
`priceFamily` on any marked clock space with `GoodSet` has:
(1) the individual price identity `E:tt-price` on the one physical table `priceTable P F
  b₀`, in G02's exact `FlatSide.Prices` form (only `j` is in the list condition; the squares
  are at `j+1` then `j`), for every `ρ` and `b₀`;
(2) the meeting identity `F.MeetingIdentity P` (`E:tt-meeting`). -/
def PriceIdentitySupply.{u} : Prop :=
  ∀ (α : unitInterval), 0 < (α : ℝ) →
    FixedMoments.{u} α → IncrementWeights.{u} α → FlatSpatialMoments.{u} α →
    ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (N : Ω → Graphical.Counts) (B : Ω → Bits) (good : Set Ω)
      (W : ℕ → ℝ) (ζ g : ℝ),
      MarkedClocks α P N B → GoodSet P N B ζ good →
      let F := priceFamily N B (α : ℝ) W ζ g good
      (∀ (ρ b₀ : ℝ), Gaussian.FlatSide.Prices.{u} α W (priceTable P F b₀) ρ ζ g) ∧
        F.MeetingIdentity P

end TetrominoDeposition.Exchange
