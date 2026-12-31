/-
Le Chen. The score envelope, both scales and truncated moments. Book, Chapter 14. Physical
units at fixed positive α.
-/
module

public import TetrominoDeposition.Cell.ScoreEnvelopeTarget
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Cell

open Graphical

namespace Chord

open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {q π p t k r a b S C x y : ℝ}

def layerCap (p C : ℝ) (t : ℝ) :=
  (Ioc 0 C).indicator (fun _ => p) t +
    (Ioi C).indicator (fun z => p*C^2*z^(-2:ℝ)) t

lemma layer_nonneg (hp : 0 ≤ p) (hC : 0 < C) (t : ℝ) : 0 ≤ layerCap p C t :=
  add_nonneg (indicator_nonneg (fun _ _ => hp) _)
    (indicator_nonneg (fun z hz => by
      have ht : 0 < z := lt_trans hC hz
      positivity) _)

lemma layer_integral (hC : 0 < C) (p : ℝ) :
    Integrable (layerCap p C) volume ∧
    (∫ t, layerCap p C t) = 2*p*C := by
  have hi := (integrableOn_const (μ:=volume) (s:=Ioc (0:ℝ) C) (C:=p)).integrable_indicator
    measurableSet_Ioc
  have hq : IntegrableOn (fun z : ℝ => p*C^2*z^(-2:ℝ)) (Ioi C) volume :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hC).const_mul (p*C^2)
  have hu := hq.integrable_indicator measurableSet_Ioi
  refine ⟨hi.add hu,?_⟩
  unfold layerCap
  rw [integral_add hi hu,integral_indicator measurableSet_Ioc,
    integral_indicator measurableSet_Ioi,setIntegral_const,Real.volume_real_Ioc_of_le hC.le,
    sub_zero,smul_eq_mul,integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num : (-2:ℝ) < -1) hC,
    show (-2:ℝ)+1 = -1 by norm_num,Real.rpow_neg_one]
  field_simp
  ring

lemma layer_dominate {t : ℝ} (ht : 0 < t) (hl : x ≤ p)
    (hh : C < t → x ≤ p*C^2*t^(-2:ℝ)) :
    x ≤ layerCap p C t := by
  by_cases h : C < t
  · rw [layerCap,indicator_of_notMem (show t ∉ Ioc 0 C from fun g => h.not_ge g.2),
      indicator_of_mem (show t ∈ Ioi C from h),zero_add]
    exact hh h
  rw [layerCap,indicator_of_mem (show t ∈ Ioc 0 C from ⟨ht,le_of_not_gt h⟩),
    indicator_of_notMem (show t ∉ Ioi C from h),add_zero]
  exact hl

end Chord

end TetrominoDeposition.Cell
