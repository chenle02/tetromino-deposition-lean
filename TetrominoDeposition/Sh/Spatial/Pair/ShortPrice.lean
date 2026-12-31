/-
Le Chen. Sum the price window before taking moments. Book, Chapter 20. Compare
Cell/PairedContactsEndPrices.
-/
module

public import TetrominoDeposition.Sh.Spatial.Pair.ShortShift
public import TetrominoDeposition.Sh.Spatial.Pair.PriceNorm
public import TetrominoDeposition.Cell.PairedContactsEndPrices

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace TetrominoDeposition.Sh.AnchorMoment.PairBound

open Graphical

universe u

variable {Ω : Type u} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {s t : Time} {h : ℝ}

/-- At a fixed cut only prices within h of the difference of the two
free scores can contribute. Bound the count independently of that price. -/
lemma short_price (hc : Clocks P N) (hst : s ≤ t) (n p : ℕ) (hh : 1 ≤ h)
    (h₀ : ∀ᵐ w ∂P, (sites (N w) t (t-s) h).Finite)
    (h₁ : ∀ᵐ w ∂P, (sites (shift n (N w)) t (t-s) h).Finite) :
    (∑' a, weight p a * Gains.M t s n a h P N) ≤
      ∫⁻ w, ENNReal.ofReal (3*h * (1+h)^p) *
        (ENNReal.ofReal ((1 + |anchorDiff N t n w|)^p) *
        ((count (N w) t (t-s) h : ℝ≥0∞) +
         count (shift n (N w)) t (t-s) h)) ∂P := by
  classical
  let E := fun a i : ℤ => {w | contact (N w) t s n a h ∧
    ((optimum (N w) t n a - h : ℝ) : WithBot ℝ) ≤ total (N w) t s n a i}
  let G := fun a i : ℤ => (E a i).indicator (1 : Ω → ℝ≥0∞)
  have he (a i : ℤ) : NullMeasurableSet (E a i) P := Gains.counted_null hc hst n a h i
  have hm (a i : ℤ) : AEMeasurable (G a i) P := aemeasurable_one.indicator₀ (he a i)
  have eq (a : ℤ) : weight p a * Gains.M t s n a h P N =
      ∫⁻ w, weight p a * ∑' i, G a i w ∂P := by
    rw [lintegral_const_mul'' _ (AEMeasurable.tsum (hm a)), lintegral_tsum (hm a),
      Gains.M, Gains.count_sum hc hst]
    exact congrArg (weight p a * ·) (tsum_congr fun i => (lintegral_indicator_one₀ (he a i)).symm)
  simp_rw [eq]
  rw [← lintegral_tsum (fun a => (AEMeasurable.tsum (hm a)).const_mul (weight p a))]
  refine lintegral_mono_ae ?_
  filter_upwards [(depth_and_good hc).2,h₀,h₁] with w hw hw₀ hw₁
  refine Cell.PairedEnd.price_sum (anchorDiff N t n w) hh p (fun a => ∑' i, G a i w) _ ?_ ?_
  · intro a ha
    refine price_range hw hst (n := n) ?_
    by_contra hbad
    exact ha (tsum_eq_zero_iff.mpr fun i => indicator_of_notMem
      (show w ∉ E a i from fun hwi => hbad hwi.1) _)
  · intro a
    have hf := Gains.near_finite hw hst n a h
    rw [tsum_eq_sum (s := hf.toFinset) (fun i hi => by
      refine indicator_of_notMem (show w ∉ E a i from fun he' => hi ?_) _
      exact hf.mem_toFinset.mpr he'.2)]
    refine le_trans (b := ∑ _i ∈ hf.toFinset, (1:ℝ≥0∞)) (Finset.sum_le_sum ?_) ?_
    · intro i _
      simp only [G, indicator_apply, Pi.one_apply]
      split <;> simp
    · rw [Finset.sum_const, nsmul_eq_mul, mul_one, ← Nat.cast_add, Nat.cast_le,
        ← ncard_eq_toFinset_card _ hf]
      exact short_near hw hst n a h hw₀ hw₁

end TetrominoDeposition.Sh.AnchorMoment.PairBound
