/-
Le Chen. Unit (iii) AffineTails: summability of `C * exp (-(c₁ A' + c₂ |i|))` over
`i : ℤ` from finite geometric sum bounds, and the outer-measure bound for a
countable union of possibly non-measurable events with summable probability
bounds. Used for box unions in the lower tail without measurability of
`innerBad`.
-/

module

public import TetrominoDeposition.Speed.AffineTails.GeomSum
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Topology.Algebra.InfiniteSum.Real
public import Mathlib.Topology.Algebra.InfiniteSum.ENNReal

@[expose] public section
noncomputable section

open MeasureTheory Filter Set Finset
open scoped ENNReal

namespace TetrominoDeposition.Speed
namespace AffineTails

lemma exp_neg_mul_abs_eq_pow (c₂ : ℝ) (i : ℤ) :
    Real.exp (-c₂ * |(i : ℝ)|) = Real.exp (-c₂) ^ i.natAbs := by
  rw [exp_pow_eq (-c₂) i.natAbs, int_natAbs_cast_real]

lemma summable_C_exp_abs {C c₁ A c₂ : ℝ} (hC : 0 ≤ C) (hc₂ : 0 < c₂) :
    Summable (fun i : ℤ => C * Real.exp (-(c₁ * A + c₂ * |(i : ℝ)|))) := by
  have hq0 : (0 : ℝ) ≤ Real.exp (-c₂) := (Real.exp_pos _).le
  have hq1 : Real.exp (-c₂) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hc0 : 0 ≤ C * Real.exp (-(c₁ * A)) := by positivity
  have hpt : ∀ i : ℤ, C * Real.exp (-(c₁ * A + c₂ * |(i : ℝ)|)) =
      (C * Real.exp (-(c₁ * A))) * Real.exp (-c₂) ^ i.natAbs := by
    intro i
    have he : -(c₁ * A + c₂ * |(i : ℝ)|) = -(c₁ * A) + (-c₂ * |(i : ℝ)|) := by ring
    rw [he, Real.exp_add, exp_neg_mul_abs_eq_pow]
    ring
  apply summable_of_sum_le (c := (C * Real.exp (-(c₁ * A))) * (2 * (1 - Real.exp (-c₂))⁻¹))
  · intro i
    exact mul_nonneg hC (Real.exp_pos _).le
  · intro s
    have hM : ∀ i ∈ s, i.natAbs ≤ s.sup Int.natAbs :=
      fun i hi => Finset.le_sup (f := Int.natAbs) hi
    calc ∑ i ∈ s, C * Real.exp (-(c₁ * A + c₂ * |(i : ℝ)|))
        = (C * Real.exp (-(c₁ * A))) * ∑ i ∈ s, Real.exp (-c₂) ^ i.natAbs := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl (fun i _ => hpt i)
      _ ≤ (C * Real.exp (-(c₁ * A))) * (2 * ∑ n ∈ Finset.range (s.sup Int.natAbs + 1), Real.exp (-c₂) ^ n) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact sum_int_abs_le_two_sum_range (fun n => pow_nonneg hq0 n) s hM
      _ ≤ (C * Real.exp (-(c₁ * A))) * (2 * (1 - Real.exp (-c₂))⁻¹) := by
          apply mul_le_mul_of_nonneg_left _ hc0
          exact mul_le_mul_of_nonneg_left (sum_range_geom_le hq0 hq1 _) (by norm_num)

lemma prob_real_iUnion_int_le {S : Type*} [MeasurableSpace S] {P : Measure S}
    [IsProbabilityMeasure P] {E : ℤ → Set S} {f : ℤ → ℝ} (hf0 : ∀ i, 0 ≤ f i)
    (hf_sum : Summable f) (hE : ∀ i, P.real (E i) ≤ f i) :
    P.real (⋃ i : ℤ, E i) ≤ ∑' i : ℤ, f i := by
  have hP_i : ∀ i : ℤ, P (E i) ≤ ENNReal.ofReal (f i) := by
    intro i
    have h1 : P (E i) ≤ ENNReal.ofReal (P.real (E i)) := by
      rw [measureReal_def]
      exact le_of_eq (ENNReal.ofReal_toReal (measure_ne_top P (E i))).symm
    exact le_trans h1 (ENNReal.ofReal_le_ofReal (hE i))
  have hU : P (⋃ i : ℤ, E i) ≤ ENNReal.ofReal (∑' i : ℤ, f i) := by
    refine le_trans (measure_iUnion_le E) ?_
    rw [ENNReal.ofReal_tsum_of_nonneg hf0 hf_sum]
    exact tsum_le_tsum (fun a => hP_i a)
  have hS0 : (0 : ℝ) ≤ ∑' i : ℤ, f i := tsum_nonneg hf0
  rw [measureReal_def]
  have h2 := ENNReal.toReal_mono (ENNReal.ofReal_ne_top) hU
  rwa [ENNReal.toReal_ofReal hS0] at h2

end AffineTails
end TetrominoDeposition.Speed
