/-
Le Chen. T:sh-order. Cost of a successful weighted replacement. Book, Chapter 20. The
choice can depend on the old field.
-/
module

public import TetrominoDeposition.Cell.SiteRedrawWeight

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.Contacts

open Graphical
open Cell (Bits ClockField clocksOf clocks_meas)
open Cell.BoxRedraw (redraw redraw_meas)
open Cell.Competition (redraw_lintegral)

/-- A deterministic countable menu of redraws. At each old record of positive
weight one choice succeeds with probability at least ε. The new weights can
include tests of the unchanged prefix. No selection function is required. -/
lemma weighted_draw {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {N : Ω → Counts} {M : Ω → Bits} {α : unitInterval} (hc : MarkedClocks α μ N M)
    {ι : Type*} [Countable ι] (S : ι → Set ℤ) (u v : ι → Time) (huv : ∀ q, u q ≤ v q)
    {ε : ℝ≥0∞} (hε : ε ≠ ∞) (W : Ω → ℝ≥0∞) (K : ι → ClockField → ℝ≥0∞)
    (mK : ∀ q, Measurable (K q))
    (win : ∀ᵐ x ∂μ, W x ≠ 0 → ∃ q,
      ε ≤ μ {y | W x ≤ K q (redraw (S q) (u q) (v q) (clocksOf N M x) (clocksOf N M y))}) :
    ε * (∫⁻ x, W x ∂μ) ≤ ∫⁻ x, ∑' q, K q (clocksOf N M x) ∂μ := by
  let X := clocksOf N M
  let Y := fun (q : ι) (p : Ω × Ω) => K q (redraw (S q) (u q) (v q) (X p.1) (X p.2))
  have mX : Measurable X := clocks_meas hc
  have mY : ∀ q, Measurable (Y q) := fun q => (mK q).comp
    ((redraw_meas _ _ _).comp ((mX.comp measurable_fst).prodMk (mX.comp measurable_snd)))
  calc
    ε * (∫⁻ x, W x ∂μ) ≤ ∫⁻ p, ∑' q, Y q p ∂μ.prod μ := by
      rw [← lintegral_const_mul' _ _ hε, lintegral_prod _ (Measurable.tsum mY).aemeasurable]
      refine lintegral_mono_ae ?_
      filter_upwards [win] with x hx
      by_cases h : W x = 0
      · rw [h, mul_zero]
        exact bot_le
      obtain ⟨q,hq⟩ := hx h
      rw [mul_comm]
      have my : Measurable (fun y => Y q (x,y)) := (mY q).comp measurable_prodMk_left
      calc
        W x * ε ≤ W x * μ {y | W x ≤ Y q (x,y)} := mul_le_mul_right hq _
        _ ≤ ∫⁻ y, Y q (x,y) ∂μ := mul_meas_ge_le_lintegral my _
        _ ≤ _ := lintegral_mono fun y => le_tsum (fun j => Y j (x,y)) q
    _ = _ := by
      rw [lintegral_tsum (fun q => (mY q).aemeasurable),
        lintegral_tsum (f := fun q x => K q (clocksOf N M x)) (fun q => ((mK q).comp mX).aemeasurable)]
      exact tsum_congr fun q => redraw_lintegral hc (S q) (huv q) (mK q)

end TetrominoDeposition.Sh.Contacts
