/-
Le Chen. From upper-tail association to covariance by two layer-cake integrals. Book
L:rc-early, Chapter 17.
-/
module

public import TetrominoDeposition.Ring.EarlyLower.Positive
public import Mathlib.MeasureTheory.Integral.Layercake
public import Mathlib.MeasureTheory.Measure.WithDensity

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Ring.Early

open Graphical Returns

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Integrate the first threshold on a restriction, then the second
threshold under the measure with density X. -/
lemma covariance_of_tails {X Y : Ω → ℝ} (mx : Measurable X) (my : Measurable Y)
    (nx : ∀ ω, 0 ≤ X ω) (ny : ∀ ω, 0 ≤ Y ω) (hx : MemLp X 2 P) (hy : MemLp Y 2 P)
    (h : ∀ a b : ℝ, P {ω | a < X ω} * P {ω | b < Y ω} ≤
      P ({ω | a < X ω} ∩ {ω | b < Y ω})) : 0 ≤ covariance X Y P := by
  let U := fun ω => ENNReal.ofReal (X ω)
  let V := fun ω => ENNReal.ofReal (Y ω)
  have aux (b : ℝ) : (∫⁻ ω, U ω ∂P) * P {ω | b < Y ω} ≤
      P.withDensity U {ω | b < Y ω} := by
    rw [withDensity_apply U (measurableSet_lt measurable_const my)]
    unfold U
    rw [lintegral_eq_lintegral_meas_lt P (.of_forall nx) mx.aemeasurable,
      lintegral_eq_lintegral_meas_lt (P.restrict {ω | b < Y ω}) (.of_forall nx) mx.aemeasurable]
    refine (lintegral_mul_const_le _ _).trans (lintegral_mono fun a => ?_)
    rw [Measure.restrict_apply (measurableSet_lt measurable_const mx)]
    exact h a b
  have key : (∫⁻ ω, U ω ∂P) * (∫⁻ ω, V ω ∂P) ≤ ∫⁻ ω, (U * V) ω ∂P := by
    rw [← lintegral_withDensity_eq_lintegral_mul P
      (show Measurable U from mx.ennreal_ofReal) (show Measurable V from my.ennreal_ofReal)]
    unfold V
    rw [lintegral_eq_lintegral_meas_lt P (.of_forall ny) my.aemeasurable,
      lintegral_eq_lintegral_meas_lt (P.withDensity U) (.of_forall ny) my.aemeasurable]
    exact (lintegral_const_mul_le _ _).trans (lintegral_mono aux)
  have np : ∀ ω, 0 ≤ (X * Y) ω := fun ω => mul_nonneg (nx ω) (ny ω)
  rw [covariance_eq_sub hx hy,sub_nonneg,← ENNReal.ofReal_le_ofReal_iff (integral_nonneg np),
    ENNReal.ofReal_mul (integral_nonneg nx),
    ofReal_integral_eq_lintegral_ofReal (hx.integrable one_le_two) (.of_forall nx),
    ofReal_integral_eq_lintegral_ofReal (hy.integrable one_le_two) (.of_forall ny),
    ofReal_integral_eq_lintegral_ofReal (hx.integrable_mul hy) (.of_forall np)]
  exact key.trans_eq (lintegral_congr fun ω => (ENNReal.ofReal_mul (nx ω)).symm)

end TetrominoDeposition.Ring.Early
