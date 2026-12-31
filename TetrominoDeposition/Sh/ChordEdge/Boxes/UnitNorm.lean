/-
Le Chen. P:sh-chord B1. A normalized positive part and its two list tails. Book, Chapter 20.
-/
module

public import TetrominoDeposition.Sh.ChordEdge.Boxes.Sizes
public import Mathlib.MeasureTheory.Function.LpSeminorm.ChebyshevMarkov

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal

namespace TetrominoDeposition.Sh.ChordEdge.Boxes

open Graphical Cell

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {N : Ω → Counts} {B : Ω → Marks} {μ : Measure Mark} [IsProbabilityMeasure μ]
  {r T v M D C L c p σ ρ b ε η : ℝ} {k : ℕ} {t : Time}

variable {A : Ω → ℝ}

omit [IsProbabilityMeasure P] [IsProbabilityMeasure μ] in
lemma unit_norm (hs : Sizes μ P N B v) (hr : 1 ≤ r) (hT : r ≤ T)
    (hm : AEMeasurable A P) (ha : ∀ᵐ ω ∂P,
      ‖A ω‖ ≤ X μ N B v r ω / scale μ P N B v T r) :
    MemLp A 80 P ∧ eLpNorm A 80 P ≤ 1 := by
  obtain ⟨hx,hb⟩ := scaled_X hs hr hT
  let M := scale μ P N B v T r
  have hp : 0 < M := zero_lt_one.trans_le (scale_one hr)
  have he : ∀ᵐ ω ∂P, ‖A ω‖ ≤ (M⁻¹ • X μ N B v r) ω := by
    simpa only [Pi.smul_apply,smul_eq_mul,← div_eq_inv_mul] using ha
  refine ⟨(hx.const_smul M⁻¹).mono' hm.aestronglyMeasurable he,?_⟩
  refine (eLpNorm_mono_ae_real hm.aestronglyMeasurable he).trans ?_
  rw [eLpNorm_const_smul,Real.eNorm_eq_ofReal_abs,abs_of_pos (inv_pos.mpr hp)]
  refine (mul_le_mul_right hb _).trans_eq ?_
  rw [← ENNReal.ofReal_mul (inv_pos.mpr hp).le]
  change ENNReal.ofReal (M⁻¹ * M) = 1
  rw [inv_mul_cancel₀ hp.ne',ENNReal.ofReal_one]

omit [IsProbabilityMeasure P] in
lemma unit_tail (h : eLpNorm A 80 P ≤ 1) {u : ℝ} (hu : 0 < u) :
    P {ω | u < A ω} ≤ ENNReal.ofReal ((1 / u) ^ (2 * 40)) := by
  have he := meas_ge_le_mul_pow_eLpNorm_eNorm P (p := 80) (f := A) (by norm_num)
    (by norm_num) (ENNReal.ofReal_pos.mpr hu).ne' (fun e => (ENNReal.ofReal_ne_top e).elim)
  refine (measure_mono ?_).trans (he.trans ?_)
  · intro ω hw
    rw [mem_ofPred_eq,Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal ((le_of_lt hw).trans (le_abs_self _))
  · refine (mul_le_mul_right (ENNReal.rpow_le_rpow h ENNReal.toReal_nonneg) _).trans ?_
    rw [ENNReal.one_rpow,mul_one,one_div,ENNReal.ofReal_pow (by positivity),
      ENNReal.ofReal_inv_of_pos hu]
    rw [← ENNReal.rpow_natCast]
    norm_num

omit [IsProbabilityMeasure P] in
lemma excess_tail (h : eLpNorm A 80 P ≤ 1) (hL : 0 < L) {u : ℝ} (hu : 0 < u) :
    P {ω | u < max (A ω - L) 0} ≤ ENNReal.ofReal ((L⁻¹ / u) ^ (2 * 20)) := by
  refine (measure_mono ?_).trans ((unit_tail h (add_pos hu hL)).trans ?_)
  · intro ω hw
    exact add_lt_of_lt_sub_right (lt_of_not_ge fun h' => not_lt_of_ge
      (max_le h' hu.le) hw)
  · apply ENNReal.ofReal_le_ofReal
    rw [show 2 * 40 = 2 * (2 * 20 : ℕ) from rfl,pow_mul,div_pow,one_pow]
    apply pow_le_pow_left₀ (by positivity)
    rw [show L⁻¹ / u = 1 / (L * u) by rw [div_eq_mul_inv,← mul_inv,one_div]]
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith [mul_pos hL hu])

end TetrominoDeposition.Sh.ChordEdge.Boxes
