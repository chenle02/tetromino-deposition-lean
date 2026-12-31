/-
Le Chen. T:sh-order. The gain at all integer prices pays for meetings on the latest
half of the history, up to an arbitrary total error. Book, Chapter 20, E:sh-contacts-4.
-/
module

public import TetrominoDeposition.Sh.Lower.PaymentShort
public import TetrominoDeposition.Sh.Lower.PaymentLimit
public import TetrominoDeposition.Sh.Lower.TieBound
public import TetrominoDeposition.Sh.Lower.CostSmall
public import TetrominoDeposition.Sh.Lower.PriceLower

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped ENNReal

namespace TetrominoDeposition.Sh.Lower

open Graphical
open Cell.IncrementPrices (pairRate pairRate_pos)

universe u

/-- The positive slack at each price gives strict room for the limit
from finite boxes. It costs at most half of the error budget. -/
lemma paid_prices (hd : MoveDuality) (hg : MoveGain) (hh : AnchorHinge.{u})
    (hj : AnchorContacts.{u}) (hL : AnchorSpatial.{u}) (hR : AnchorRedraw.{u})
    (hid : AnchorPriceIdentity.{u}) : AnchorPriceLower.{u} := by
  apply price_lower hid
  intro ε hε
  obtain ⟨om,h₀,h₁,hsmall⟩ := fail_cost_small hj
  obtain ⟨J,D,c',hJ,hD,hc',hcost⟩ := tie_bound hL hR om h₀ h₁
  have hε' : 0 < ε/4 := by positivity
  obtain ⟨L,hL'⟩ := hsmall J D c' hJ hD hc' (ε/4) hε'
  obtain ⟨Δ,hΔ,hΔ1,hline⟩ := hcost L
  have hp : 0 < pairRate 1 Δ :=
    pairRate_pos (show 0 < ((1:unitInterval):ℝ) from zero_lt_one) hΔ
  refine ⟨pairRate 1 Δ,hp,?_⟩
  intro Ω _ P _ N hN t ht n hn
  have h2 : (2:ℝ) ≤ t := by exact_mod_cast ht
  have hΔr : Δ ≤ t/2 := hΔ1.trans (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
  let I := fun a : ℤ => ∫⁻ s in Ioc ((t:ℝ)/2) (t:ℝ),
    failCost P N t s.toNNReal n a J D c' om L +
      ∑' e : ℕ, failCost P N t s.toNNReal n a J D c' om (L+e)
  have hI : ∑' a, I a ≤ ENNReal.ofReal (ε/4) := hL' L le_rfl Ω P N hN t ht n hn
  have hIt : ∀ a, I a ≠ ⊤ :=
    ne_top_of_tsum_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hI)
  obtain ⟨δ,hδ,hδs⟩ := ENNReal.exists_pos_sum_of_countable'
    (ENNReal.ofReal_pos.2 hε').ne' ℤ
  let F := fun a : ℤ => 2 * (I a + δ a)
  have hF : ∑' a, F a ≤ ENNReal.ofReal ε := by
    unfold F
    rw [ENNReal.tsum_mul_left, tsum_add]
    calc
      _ ≤ 2 * (ENNReal.ofReal (ε/4) + ENNReal.ofReal (ε/4)) :=
        mul_le_mul_right (add_le_add hI hδs.le) _
      _ = ENNReal.ofReal ε := by
        rw [← ENNReal.ofReal_add hε'.le hε'.le,
          show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring
  have hFa := ne_top_of_tsum_ne_top (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF)
  refine ⟨F,hF,fun a => ?_⟩
  have hm : (∫⁻ s in Ioc (((t/2 : Time)):ℝ) (t:ℝ),
      P {ω | lineTie (N ω) t s.toNNReal n a Δ}) < I a + δ a := by
    refine lt_of_le_of_lt ?_ (ENNReal.lt_add_right (hIt a) (hδ a).ne')
    rw [NNReal.coe_div, NNReal.coe_ofNat]
    refine setLIntegral_mono' measurableSet_Ioc fun s hs => ?_
    have hpos : 0 < s.toNNReal := Real.toNNReal_pos.mpr (by linarith [hs.1])
    exact hline Ω P N hN t s.toNNReal hpos (Real.toNNReal_le_iff_le_coe.2 hs.2) n hn a
  refine pay_short hd hg hh hN hn hΔr a ?_
  filter_upwards [short_line hd hg hN hn a Δ (t/2) t hm] with q hq
  exact ENNReal.toReal_mono (hFa a) hq

end TetrominoDeposition.Sh.Lower
