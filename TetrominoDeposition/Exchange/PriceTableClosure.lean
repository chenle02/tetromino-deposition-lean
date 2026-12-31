/-
Le Chen. X01 PriceSampleSupply closure on the physical family. All twelve Sample.Regular
fields are given by price_regular (DoubleMeas); Tabulates holds by
definition of priceTable for every bad.
-/
module

public import TetrominoDeposition.Exchange.PriceTableTarget
public import TetrominoDeposition.Exchange.PriceTable.DoubleMeas

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange

open Graphical Cell

universe u

theorem priceSampleSupply : PriceSampleSupply.{u} := by
  intro α W ζ g Ω _ P _ N B good hMC hGood
  dsimp only
  refine ⟨fun n l => PriceTable.DoubleRing.price_regular hMC hGood n l, ?_⟩
  intro ρ b₀ bad
  apply Filter.Eventually.of_forall
  intro n l hl
  simp [priceTable, Family.experiment, Ordered.totals,
    Ordered.Experiment.bulkX, Ordered.Experiment.bulkY]

end TetrominoDeposition.Exchange
