/- Le Chen. J3, Chapter 20. -/
module

public import TetrominoDeposition.Sh.Swap.MassProofData

public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter Function
open scoped Classical ENNReal NNReal

namespace TetrominoDeposition.Sh.Swap

open Graphical Shells Anchor Exchange
open Shells.Variables (Scales radius side)

universe u

namespace Restore

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {n A B : ℝ} {X : Ω → ℝ} {E : Set Ω}

omit [IsProbabilityMeasure P] in
lemma first_bound (h : Cuts.Bound P X 1 A) :
    Integrable X P ∧ (∫ ω, X ω ∂P) ≤ A := by
  rw [Cuts.Bound,ENNReal.ofReal_one] at h
  refine ⟨memLp_one_iff_integrable.mp h.1,le_trans ?_ h.2⟩
  rw [lpNorm_one_eq_integral_norm h.1.aestronglyMeasurable]
  apply (le_abs_self _).trans
  rw [← Real.norm_eq_abs]
  exact norm_integral_le_integral_norm X

-- Hölder step adapted from CutMass/Moments.rare.

lemma rare {p a b e : ℝ} (hp : 1 ≤ p) (hn : 1 ≤ n) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hx : Cuts.Bound P X (2*p) (A * n ^ a)) (hE : MeasurableSet E)
    (h : P.real E ≤ B * n ^ (-b)) (he : a - b / (2*p) ≤ e) :
    Cuts.Bound P (E.indicator X) p ((A * B ^ (2*p)⁻¹) * n ^ e) := by
  have hp' : 0 < p := by linarith
  have hn' : 0 < n := by linarith
  have hpq := ENNReal.ofReal_le_ofReal (show p ≤ 2*p by linarith)
  refine ⟨(hx.1.mono_exponent hpq).indicator hE.nullMeasurableSet, ?_⟩
  have hi := eLpNorm_le_eLpNorm_mul_rpow_measure_univ hpq
    (hx.1.aestronglyMeasurable.restrict (s := E))
  rw [Measure.restrict_apply_univ, ENNReal.toReal_ofReal hp'.le,
    ENNReal.toReal_ofReal (by positivity : 0 ≤ 2*p),
    show 1/p - 1/(2*p) = (2*p)⁻¹ by field_simp; ring] at hi
  rw [← toReal_eLpNorm, eLpNorm_indicator_eq_eLpNorm_restrict hE.nullMeasurableSet]
  have hi' := hi.trans (mul_le_mul_of_nonneg_right (eLpNorm_mono_measure X Measure.restrict_le_self) (by positivity))
  have ht := ENNReal.toReal_mono (ENNReal.mul_ne_top hx.1.eLpNorm_ne_top
    (ENNReal.rpow_ne_top_of_nonneg (by positivity) (measure_ne_top P E))) hi'
  rw [ENNReal.toReal_mul, ← ENNReal.toReal_rpow, toReal_eLpNorm] at ht
  refine ht.trans ((mul_le_mul hx.2 (Real.rpow_le_rpow measureReal_nonneg h
    (by positivity : 0 ≤ (2*p)⁻¹)) (by positivity) (by positivity)).trans ?_)
  rw [Real.mul_rpow hB (by positivity), ← Real.rpow_mul hn'.le,
    mul_mul_mul_comm, ← Real.rpow_add hn', neg_mul, ← div_eq_mul_inv, ← sub_eq_add_neg]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn he) (by positivity)

lemma far_bound (hn : 1 ≤ n) (ha : 0 ≤ A) (hb : 0 ≤ B)
    (h : Cuts.Bound P X 2 (A * n ^ (1:ℝ))) (he : MeasurableSet E)
    (hp : P.real E ≤ B * n ^ (-(4:ℝ))) :
    Cuts.Bound P (E.indicator X) 1 ((A * B ^ (2:ℝ)⁻¹) * n ^ (-(1:ℝ))) := by
  simpa only [mul_one] using rare (p := 1) (a := 1) (b := 4) (e := -1)
    le_rfl hn ha hb (by simpa only [mul_one] using h) he hp (by norm_num)

end Restore

end TetrominoDeposition.Sh.Swap
