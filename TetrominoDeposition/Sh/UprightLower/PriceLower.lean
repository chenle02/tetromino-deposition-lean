/- Le Chen. I6. Adapted from Sh/Lower/PriceLower. Book, Chapter 20. -/
module

public import TetrominoDeposition.Sh.UprightLower.PriceSum
public import TetrominoDeposition.Sh.UprightLower.BoardRead

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory
open scoped ENNReal

namespace TetrominoDeposition.Sh.Upright.Ties

open Graphical

universe u

lemma price_lower (hid : Identity.{u})
    (hp : ∀ ε : ℝ, 0 < ε → ∃ c : ℝ, 0 < c ∧
      ∀ (Ω : Type u) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
        (N : Ω → Counts), Clocks P N → ∀ t : Time, 2 ≤ t → ∀ n : ℕ, 1 ≤ n →
        ∃ F : ℤ → ℝ≥0∞, (∑' a, F a) ≤ ENNReal.ofReal ε ∧
          ∀ a : ℤ, c * (P.real {ω | Meet N t n ω ∧ diff N t n ω = (a:ℝ)/4} -
            (F a).toReal) ≤ gain P N t n a) :
    PriceLower.{u} := by
  intro ε hε
  obtain ⟨c,hc,hpay⟩ := hp ε hε
  refine ⟨c,hc,?_⟩
  intro Ω _ P _ N hN t ht n hn S
  obtain ⟨hi,_,_,_,hs⟩ := hid Ω P N hN t ht n hn
  obtain ⟨F,hF,hp'⟩ := hpay Ω P N hN t ht n hn
  have hd : Summable (gain P N t n) := by
    have hg := hs.summable.mul_left 4
    exact hg.congr fun a => by ring
  exact price_set_bound hc hε (Meet_null hN t n) hi.aemeasurable hd hF hp' S

end TetrominoDeposition.Sh.Upright.Ties
