/-
Le Chen. A bounded local test for the absolute first moment. Book, Chapter 15 (E:fixed-rough).
-/
module

public import TetrominoDeposition.Cell.StationaryMomentsUpper

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell

open Graphical

namespace StationaryMoments

/-- Bound the discarded part of a second moment by the fourth moment. -/
lemma clipped {S : Type*} [MeasurableSpace S] {μ : Measure S} [IsProbabilityMeasure μ]
    {f : S → ℝ} {a : ℝ} (ha : 0 < a) (hm : AEMeasurable f μ)
    (hi : Integrable (fun x => f x ^ 4) μ) :
    (∫ x, f x ^ 2 ∂μ) ≤ a * (∫ x, min |f x| a ∂μ) + (∫ x, f x ^ 4 ∂μ) / a^2 := by
  have hg : Integrable (fun x => min |f x| a) μ := by
    refine Integrable.of_bound ((continuous_abs.measurable.comp_aemeasurable hm).min aemeasurable_const).aestronglyMeasurable a
      (Eventually.of_forall fun x => ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (le_min (abs_nonneg _) ha.le)]
    exact min_le_right _ _
  rw [← integral_const_mul, ← integral_div, ← integral_add (hg.const_mul a) (hi.div_const _)]
  apply integral_mono_of_nonneg (Eventually.of_forall fun x => sq_nonneg _)
    ((hg.const_mul a).add (hi.div_const _))
  refine Eventually.of_forall fun x => ?_
  change f x ^ 2 ≤ a * min |f x| a + f x ^ 4 / a^2
  rcases le_total |f x| a with h | h
  · rw [min_eq_left h]
    exact le_add_of_le_of_nonneg (by nlinarith [sq_abs (f x), abs_nonneg (f x)]) (by positivity)
  · rw [min_eq_right h]
    refine le_add_of_nonneg_of_le (by positivity) ((le_div_iff₀ (by positivity)).mpr ?_)
    have hh : a^2 ≤ f x ^ 2 := by nlinarith [sq_abs (f x)]
    exact (mul_le_mul_of_nonneg_left hh (sq_nonneg _)).trans_eq (by ring)

lemma flat_lower {Ω : Type*} [MeasurableSpace Ω] {X : Ages.Diagram Ω}
    {K : ℕ → ℝ} (hf : flat X K) (hlo : FlatIncrementLower X) :
    ∃ L c : ℝ, 0 < L ∧ 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ᶠ t in atTop,
      c * Real.sqrt n ≤ ∫ ω, min |inc X n 0 (X.physical t) ω| (L * Real.sqrt n) ∂X.law := by
  obtain ⟨c, hc, h⟩ := hlo
  let L := max 1 (K 4 / (c/2))
  have hL : 1 ≤ L := le_max_left _ _
  have hL' := zero_lt_one.trans_le hL
  have hK : K 4 ≤ (c/2) * L^2 := by
    rw [mul_comm, ← div_le_iff₀ (by positivity : 0 < c/2)]
    exact (show K 4 / (c/2) ≤ L from le_max_right _ _).trans (by nlinarith)
  refine ⟨L, (c/2)/L, hL', by positivity, fun n hn => ?_⟩
  obtain ⟨t₀, hlow⟩ := h n hn
  have hn' : 1 ≤ n := by omega
  have hn₀ : 0 < (n : ℝ) := by positivity
  let a := L * Real.sqrt n
  have ha : 0 < a := by unfold a; positivity
  filter_upwards [large_age X 1, large_age X t₀] with t ht ht'
  let D := inc X n 0 (X.physical t)
  have hm : AEMeasurable D X.law := by
    have hy := (hf _ ht 4 le_rfl 0 n hn').1
    simp only [zero_add] at hy
    exact hy
  obtain ⟨hi, hb⟩ := fourth (hf _ ht) hn'
  have htail : (∫ ω, D ω ^ 4 ∂X.law) / a^2 ≤ c/2 * n := by
    apply (div_le_iff₀ (by positivity : 0 < a^2)).mpr
    refine hb.trans ((mul_le_mul_of_nonneg_right hK (sq_nonneg _)).trans_eq ?_)
    unfold a
    rw [mul_pow L, Real.sq_sqrt hn₀.le]
    ring
  have h₂ : c * n ≤ ∫ ω, D ω ^ 2 ∂X.law := hlow _ ht'
  have h₃ := clipped ha hm hi
  have h₄ : (c/2/L * Real.sqrt n) * a = c/2 * n := by
    unfold a
    rw [mul_mul_mul_comm, div_mul_cancel₀ _ hL'.ne', ← sq, Real.sq_sqrt hn₀.le]
  change c/2/L * Real.sqrt n ≤ ∫ ω, min |D ω| a ∂X.law
  apply le_of_mul_le_mul_right _ ha
  rw [h₄]
  linarith only [h₂, h₃, htail]

end StationaryMoments

end TetrominoDeposition.Cell
