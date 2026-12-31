/-
Le Chen. First line of E:sh-contacts-4 for any set of prices. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.Lower.PriceSum
public import TetrominoDeposition.Sh.Lower.BoardRead

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Sh.Lower

open Graphical

universe u

lemma price_lower (hid : AnchorPriceIdentity.{u})
    (hp : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
        ∃ F : ℤ → ℝ≥0∞, (∑' a, F a) ≤ ENNReal.ofReal ε ∧
          ∀ a : ℤ, c * (P.real {ω | anchorMeet N t n ω ∧ anchorDiff N t n ω = (a:ℝ)} -
            (F a).toReal) ≤ anchorPriceGain P N t n a) :
    AnchorPriceLower.{u} := by
  intro ε hε
  obtain ⟨c,hc,hpay⟩ := hp ε hε
  refine ⟨c,hc,?_⟩
  intro Ω _ P _ N hN t ht n hn S
  obtain ⟨hi,_,_,_,hs⟩ := hid Ω P N hN t ht n hn
  obtain ⟨F,hF,hp'⟩ := hpay Ω P N hN t ht n hn
  exact price_set_bound hc hε (anchorMeet_null hN t n) hi.aemeasurable hs.summable hF hp' S

end TetrominoDeposition.Sh.Lower
