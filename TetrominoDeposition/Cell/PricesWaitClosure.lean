/-
Le Chen. The wait count: the prices of the contacts give the prices of the increments. The
producer follows once the contact recursion is proved. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.IncrementPricesTarget
public import TetrominoDeposition.Cell.PricesWaitPay
public import TetrominoDeposition.Cell.PricesWaitCost
public import TetrominoDeposition.Cell.RangeCoverClosure
public import TetrominoDeposition.Cell.CoverClosure
public import TetrominoDeposition.Cell.SpatialComparisonClosure
public import TetrominoDeposition.Cell.PricedFromRecursion
public import TetrominoDeposition.Cell.ExpectedPowers
public import TetrominoDeposition.Cell.DifferencePowers

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Cell

open Graphical Competition IncrementPrices

universe u

/-- The integer prices split any event. -/
lemma Competition.price_split {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {N : Ω → Counts} {B : Ω → Bits} {α : unitInterval}
    (h : MarkedClocks α P N B) (t : Time) (y : ℤ) (E : Set Ω)
    (hs : Summable fun a : ℤ => P.real {ω | ω ∈ E ∧ diffScore N B t y 0 ω = a}) :
    P.real E ≤ ∑' a : ℤ, P.real {ω | ω ∈ E ∧ diffScore N B t y 0 ω = a} := by
  refine ENNReal.toReal_le_of_le_ofReal (tsum_nonneg fun a => measureReal_nonneg) ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun a => measureReal_nonneg) hs,
    tsum_congr fun a => ofReal_measureReal]
  refine (measure_mono_ae ?_).trans (measure_iUnion_le _)
  filter_upwards [integer_diff h t y] with ω ⟨a,ha⟩ hω
  exact mem_iUnion.2 ⟨a,hω,ha⟩

theorem pricesFromContacts : PricesFromContacts.{u} := by
  intro α hα hslope hJ
  have hR : RangeCover.{u} α := rangeFromCover α hα
    (coverFromComparison α hα hslope (comparisonSupply α hα))
  obtain ⟨Δ,hΔ,hΔ1,hW⟩ := wait_cost hR hJ (show (0:ℝ) < 1/32 by norm_num)
  have hp := pairRate_pos hα hΔ
  refine ⟨pairRate α Δ,hp,fun Ω _ P _ N B hc t ht n hn => ?_⟩
  intro H
  have hy : (1:ℤ) ≤ n := by exact_mod_cast hn
  have hr : t/2 ≤ t := by rw [← NNReal.coe_le_coe]; push_cast; linarith
  have hΔr : Δ ≤ t/2 := hΔ1.trans (by rw [← NNReal.coe_le_coe]; push_cast; linarith)
  let I := fun a : ℤ => ∫⁻ s in Ioc (((t/2 : Time)):ℝ) t,
    P {ω | lineTie (N ω) (B ω) t s.toNNReal n a Δ}
  have hI : ∑' a, I a ≤ ENNReal.ofReal (1/32) :=
    (tsum_le_tsum fun a => lintegral_mono_set (Ioc_subset_Ioc_left (NNReal.coe_nonneg _))).trans
      (hW Ω P N B hc t (by linarith) n hn)
  have hIt : ∀ a, I a ≠ ⊤ := ne_top_of_tsum_ne_top (ne_top_of_le_ne_top
    ENNReal.ofReal_ne_top hI)
  obtain ⟨δ,hδ,hδs⟩ := ENNReal.exists_pos_sum_of_countable'
    (ENNReal.ofReal_pos.2 (show (0:ℝ) < 1/32 by norm_num)).ne' ℤ
  let F := fun a : ℤ => 2 * ENNReal.ofReal α * (I a + δ a)
  have hF : ∑' a, F a ≤ ENNReal.ofReal (1/8) := by
    rw [ENNReal.tsum_mul_left, tsum_add]
    calc 2 * ENNReal.ofReal α * (∑' a, I a + ∑' a, δ a)
        ≤ 2 * ENNReal.ofReal 1 * (ENNReal.ofReal (1/32) + ENNReal.ofReal (1/32)) := by
          gcongr
          exact α.2.2
      _ = ENNReal.ofReal (1/8) := by
          rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ENNReal.ofReal_one, mul_one,
            show (2:ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num)]
          norm_num
  have hFt : ∑' a, F a ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hF
  have hFa := ne_top_of_tsum_ne_top hFt
  let π := fun a : ℤ => P.real {ω | ancestor 0 (t/2) t (H ω) 0 = ancestor 0 (t/2) t (H ω) n ∧
    diffScore N B t n 0 ω = a}
  have hpay : ∀ a : ℤ, pairRate α Δ * (π a - (F a).toReal) ≤ tieCost P N B t n a := by
    intro a
    refine pay_short hc hy hr hΔr a (fun _ => false) ?_
    filter_upwards [short_line hc hy a Δ (t/2) t
      (ENNReal.lt_add_right (hIt a) (hδ a).ne')] with q hq
    exact ENNReal.toReal_mono (hFa a) hq
  have hsF : Summable fun a => (F a).toReal := ENNReal.summable_toReal hFt
  have hsT := tie_sum hc t n
  have hsπ : Summable π := by
    refine Summable.of_nonneg_of_le (fun a => measureReal_nonneg) (fun a => ?_)
      ((hsT.summable.div_const (pairRate α Δ)).add hsF)
    have := hpay a
    rw [← sub_le_iff_le_add, le_div_iff₀ hp, mul_comm]
    exact this
  have hE := price_split hc t n
    {ω | ancestor 0 (t/2) t (H ω) 0 = ancestor 0 (t/2) t (H ω) n} hsπ
  have hS : ∑' a, (F a).toReal ≤ 1/8 := by
    rw [← ENNReal.tsum_toReal_eq hFa]
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) hF
  calc _ ≤ pairRate α Δ * (∑' a, π a - ∑' a, (F a).toReal) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hE hS) hp.le
    _ = ∑' a, pairRate α Δ * (π a - (F a).toReal) := by
        rw [tsum_mul_left, hsπ.tsum_sub hsF]
    _ ≤ _ := ((hsπ.sub hsF).mul_left _).tsum_le_tsum hpay hsT.summable

/-- The producer from the contact recursion. -/
theorem incrementPricesSupply_of_recursion
    (h : ∀ α : unitInterval, 0 < (α:ℝ) → PriceSlopes.{u} α → ContactRecursion.{u} α) :
    IncrementPricesSupply.{u} := fun α hα hs =>
  pricesFromContacts α hα hs (pricedFromRecursion α hα priceCount (h α hα hs))

end TetrominoDeposition.Cell
