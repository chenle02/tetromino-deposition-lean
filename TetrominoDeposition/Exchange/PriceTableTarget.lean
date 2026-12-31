/-
Le Chen. The physical cut family, regularity and the single physical table. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Exchange.PriceSampleDefs

@[expose] public section
noncomputable section

open MeasureTheory Set
open scoped Classical

namespace TetrominoDeposition.Exchange

/-- ONE physical `Ordered.Table` for all spaces at the fixed fraction: the totals
(full integrals and bulk integrals on `(F.bulkLaw ρ n).prod P`) of the physical
family `F` with truncation power `b₀`. It is independent of the discarded sets
and of the horizon argument `N` of `Table` (`Tabulates` evaluates it at `F.N n`). -/
def priceTable {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (F : Family Ω) (b₀ : ℝ) :
    Ordered.Table :=
  fun n _N ρ l =>
    Ordered.totals ((F.bulkLaw ρ n).prod P) (F.volume ρ n)
      (F.experiment P b₀ (fun _ _ => ∅) n l)

/-- X01. For every marked clock law at fraction `α` and every shared good clock
event `good` (`GoodSet`), the physical family `priceFamily N B (α : ℝ) W ζ g good`
satisfies all twelve fields of `Sample.Regular` and its single physical table
`priceTable P F b₀` tabulates `F` (`Family.Tabulates`) for every `ρ`, `b₀` and
discarded test family `bad`. -/
def PriceSampleSupply.{u} : Prop :=
  ∀ (α : unitInterval) (W : ℕ → ℝ) (ζ g : ℝ)
    (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (N : Ω → Graphical.Counts) (B : Ω → Cell.Bits) (good : Set Ω),
    MarkedClocks α P N B → GoodSet P N B ζ good →
    let F := priceFamily N B (α : ℝ) W ζ g good
    (∀ (n : ℕ) (l : Ordered.Offers), (F.sample n l).Regular) ∧
      ∀ (ρ b₀ : ℝ) (bad : ℕ → Ordered.Offers → Set (Cut × Ω)),
        F.Tabulates P (priceTable P F b₀) ρ b₀ bad

end TetrominoDeposition.Exchange
