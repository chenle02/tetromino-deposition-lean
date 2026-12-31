/-
Le Chen. Bridge from the two cores (A) FirstMeetingCount and (B) PriceGeneratorCore to the X02
PriceIdentitySupply.
-/

module
public import TetrominoDeposition.Exchange.PriceCoresTarget
public import TetrominoDeposition.Exchange.PriceIdentity.MeetingFromCount
public import TetrominoDeposition.Exchange.PriceIdentity.PricesReduce

@[expose] public section
noncomputable section

universe u

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology Classical

namespace TetrominoDeposition.Exchange

open Graphical Cell

theorem priceIdentitySupply_of_cores (hA : FirstMeetingCount.{u})
    (hB : PriceGeneratorCore.{u}) : PriceIdentitySupply.{u} := by
  intro α hα _hf _hi _hs Ω _ P _ N B good W ζ g hMC hGood
  constructor
  · intro ρ b₀
    exact PriceIdentity.prices_of_price_id_on_law hMC hGood
      (hB α hα Ω P N B W ζ g good hMC hGood) ρ b₀
  · unfold Family.MeetingIdentity Family.Uniformly
    filter_upwards [hA α hα Ω P N B W ζ g good hMC hGood] with n hn
    intro l hl
    apply PriceIdentity.meeting_lhs_eq_of_totalCount hMC hGood n l
    exact hn l hl

end TetrominoDeposition.Exchange
