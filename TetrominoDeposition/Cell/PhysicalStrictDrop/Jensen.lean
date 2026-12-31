/-
Le Chen. The mean bound at fixed duration from the exponential strip estimate. Book, Chapter
16.
-/
module

public import TetrominoDeposition.Cell.PhysicalStrictDrop.Interface
public import Mathlib.Analysis.Convex.Integral
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic

@[expose] public section
noncomputable section

open MeasureTheory Set Filter

namespace TetrominoDeposition.Cell.PhysicalStrictDrop

/-- The exponential moment bound gives integrability before applying Jensen. -/
lemma mean_bound {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} {θ r : ℝ} {n : ℕ} (hi : Integrable X P) (_hθ : 0 < θ) (hr : 0 < r)
    (h : (∫⁻ ω, ENNReal.ofReal (Real.exp (θ * X ω)) ∂P) ≤ ENNReal.ofReal r ^ n) :
    θ * (∫ ω, X ω ∂P) ≤ (n:ℝ) * Real.log r := by
  rw [← ENNReal.ofReal_pow hr.le] at h
  have hm := (hi.const_mul θ).aemeasurable.exp
  have he : Integrable (fun ω => Real.exp (θ * X ω)) P := by
    have ht := integrable_toReal_of_lintegral_ne_top hm.ennreal_ofReal
      (h.trans_lt ENNReal.ofReal_lt_top).ne
    simpa only [ENNReal.toReal_ofReal (Real.exp_pos _).le] using ht
  have hu := convexOn_exp.map_integral_le Real.continuous_exp.continuousOn
    isClosed_univ (Eventually.of_forall fun _ => mem_univ _) (hi.const_mul θ) he
  rw [integral_const_mul] at hu
  rw [← ofReal_integral_eq_lintegral_ofReal he
    (Eventually.of_forall fun _ => (Real.exp_pos _).le)] at h
  have hb := hu.trans ((ENNReal.ofReal_le_ofReal_iff (pow_nonneg hr.le n)).mp h)
  simpa only [Real.log_exp,Real.log_pow] using Real.log_le_log (Real.exp_pos _) hb

end TetrominoDeposition.Cell.PhysicalStrictDrop
