/-
Le Chen. Returning a successful slot by integration over a second draw. Book, Chapter 15.
-/
module

public import TetrominoDeposition.Cell.LateReturnScore

@[expose] public section
noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace TetrominoDeposition.Cell

open Graphical IncrementSupply Competition Redraw

universe u

namespace LateReturn

variable {Ω : Type u} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Integrate a section lower bound. The full product law of X is
used only after the success condition has been dropped. -/
lemma slot_bound {S : Set Ω} (hs : NullMeasurableSet S μ) {T : Set (Ω × Ω)}
    {X : Ω × Ω → ClockField} {Y : Ω → ClockField} (hx : Measurable X) (hy : Measurable Y)
    (law : (μ.prod μ).map X = μ.map Y) {E : Set ClockField} (he : MeasurableSet E)
    {C : ℝ} (ok : ∀ᵐ w ∂μ, w ∈ S →
      1 ≤ ENNReal.ofReal C * μ {v | (w,v) ∈ T} ∧ ∀ᵐ v ∂μ, (w,v) ∈ T → X (w,v) ∈ E) :
    μ S ≤ ENNReal.ofReal C * μ (Y ⁻¹' E) := by
  rw [← lintegral_indicator_one₀ hs, ← Measure.map_apply hy he, ← law,
    Measure.map_apply hx he, Measure.prod_apply (hx he),
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ?_
  filter_upwards [ok] with w hw
  by_cases h : w ∈ S
  · rw [indicator_of_mem h, Pi.one_apply]
    refine (hw h).1.trans (mul_le_mul_right (measure_mono_ae ?_) _)
    exact (hw h).2
  · rw [indicator_of_notMem h]
    exact bot_le

variable {α : unitInterval} {N : Ω → Counts} {M : Ω → Bits}
  {t s : Time} {y a i : ℤ} {d : ℕ} {h η A B : ℝ}

lemma pay (hc : MarkedClocks α μ N M) (hst : s ≤ t) (hy : 1 ≤ y) {W : Ω → ℤ}
    (hw : ∀ᵐ w ∂μ, total (N w) (marks (M w)) t s y a (W w) =
      ((best (N w) (marks (M w)) t y a : ℝ) : Value))
    {S : Set Ω} (hs : NullMeasurableSet S μ)
    (sub : ∀ᵐ w ∂μ, w ∈ S → (d:ℤ) < |i - cut (N w) (marks (M w)) t s y a| ∧
      Contact (N w) (marks (M w)) t s y a h)
    (hr : Replacement μ N M t s y a i d h η A B S) :
    μ S ≤ ENNReal.ofReal (A * Real.exp (A * h^(1-η))) *
      μ ({w | (d:ℤ) < |i - cut (N w) (marks (M w)) t s y a|} ∩
        {w | Contact (N w) (marks (M w)) t s y a (B*h)} ∩
        {w | |i - W w| ≤ (d:ℤ)}) := by
  obtain ⟨X, T, hx, law, _, ok⟩ := hr
  refine (slot_bound (T := T) hs hx (clocks_meas hc) law (returned_meas t s y a i d (B*h))
    (C := A * Real.exp (A * h^(1-η))) ?_).trans (mul_le_mul_right (measure_mono_ae ?_) _)
  · filter_upwards [search_event hc.1, ok, sub] with w hn ho hsub
    intro hS
    refine ⟨(ho hS).1, ?_⟩
    filter_upwards [(ho hS).2] with v hv
    exact fun ht => improved_returned hn.1 hst hy (hsub hS).1 (hsub hS).2 (hv ht)
  · filter_upwards [search_event hc.1, hw] with w hn he
    intro hret
    obtain ⟨hf, ht, hw'⟩ := returned_line hn.1 hst (M w) hy a i d (B*h) hret
    exact ⟨⟨hf, ht⟩, hw' _ he⟩

end LateReturn

end TetrominoDeposition.Cell
