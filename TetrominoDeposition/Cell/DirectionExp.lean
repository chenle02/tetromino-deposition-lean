module

public import TetrominoDeposition.Cell.DirectionTail
public import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {C c : ℝ}

/-- Extend a tail estimate to small levels using the probability bound. -/
lemma small_levels (hC : 0 < C) (hc : 0 < c)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < X ω} ≤ C * Real.exp (-(c*z))) (z : ℝ) :
    P.real {ω | z < X ω} ≤ (C + Real.exp c) * Real.exp (-(c*z)) := by
  rcases le_total 1 z with hz | hz
  · exact (ht z hz).trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right
      (Real.exp_pos _).le) (Real.exp_pos _).le)
  have h : 1 ≤ Real.exp c * Real.exp (-(c*z)) := by
    rw [← Real.exp_add,Real.one_le_exp_iff]
    nlinarith
  exact measureReal_le_one.trans (h.trans (mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left hC.le) (Real.exp_pos _).le))

/-- A uniform exponential moment, with no measurability requirement on the
exceptional sets used to establish the strict tail bounds. -/
lemma exp_moment (hC : 0 < C) (hc : 0 < c)
    (hm : AEMeasurable X P) (hn : ∀ ω, 0 ≤ X ω)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z < X ω} ≤ C * Real.exp (-(c*z))) :
    Integrable (fun ω => Real.exp (c/2 * X ω)) P ∧
    (∫ ω, Real.exp (c/2 * X ω) ∂P) ≤ C + Real.exp c + 1 := by
  let d := c/2
  let A := C + Real.exp c
  have hd : 0 < d := by unfold d; positivity
  have hA : 0 < A := by unfold A; positivity
  let g := fun x : ℝ => Real.exp (d*x) * d
  have gc : Continuous g := by unfold g; fun_prop
  have primitive (x : ℝ) : (∫ z in (0:ℝ)..x, g z) = Real.exp (d*x) - 1 := by
    have deriv (z : ℝ) : HasDerivAt (fun u => Real.exp (d*u)) (g z) z := by
      simpa [g] using ((hasDerivAt_id' z).const_mul d).exp
    simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := x)
      (fun z _ => deriv z) (gc.intervalIntegrable _ _)
  let Y := fun ω => Real.exp (d * X ω) - 1
  have ym : AEMeasurable Y P := ((hm.const_mul d).exp).sub_const 1
  have yn : 0 ≤ᵐ[P] Y := Eventually.of_forall fun ω =>
    sub_nonneg.mpr (Real.one_le_exp_iff.mpr (mul_nonneg hd.le (hn ω)))
  have hi : IntegrableOn (fun x => A*d * Real.exp (-d*x)) (Ioi (0:ℝ)) :=
    (integrableOn_exp_mul_Ioi (neg_lt_zero.mpr hd) 0).const_mul _
  have bound : (∫⁻ ω, ENNReal.ofReal (Y ω) ∂P) ≤ ENNReal.ofReal A := by
    have layer := lintegral_comp_eq_lintegral_meas_lt_mul P
      (show 0 ≤ᵐ[P] X from Eventually.of_forall hn) hm
      (fun t _ => gc.intervalIntegrable 0 t)
      (Eventually.of_forall fun z => mul_nonneg (Real.exp_pos _).le hd.le)
    simp_rw [primitive] at layer
    have val : (∫ x in Ioi (0:ℝ), A*d * Real.exp (-d*x)) = A := by
      rw [integral_const_mul, integral_exp_mul_Ioi (neg_lt_zero.mpr hd)]
      simp only [mul_zero,Real.exp_zero]
      field_simp
    unfold Y
    rw [layer, ← val, ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall fun x => by positivity)]
    apply lintegral_mono
    intro z
    have hz := small_levels hC hc ht z
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity), measureReal_def,
      ENNReal.ofReal_toReal (measure_ne_top _ _)] at hz
    refine (mul_le_mul_of_nonneg_right hz (bot_le : (0:ℝ≥0∞) ≤ ENNReal.ofReal (g z))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    change A * Real.exp (-(c*z)) * (Real.exp (d*z) * d) ≤ _
    rw [← mul_assoc, mul_assoc A, ← Real.exp_add, show -(c*z)+d*z = -d*z by unfold d; ring]
    exact le_of_eq (by ring)
  have hy : Integrable Y P := ⟨ym.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal yn).mpr (bound.trans_lt ENNReal.ofReal_lt_top)⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hy yn,
    ENNReal.ofReal_le_ofReal_iff hA.le] at bound
  have he : (fun ω => Real.exp (c/2 * X ω)) = fun ω => Y ω + 1 := by
    funext ω
    exact (sub_add_cancel _ _).symm
  rw [he,integral_add hy (integrable_const _)]
  constructor
  · exact hy.add (integrable_const _)
  · simpa using add_le_add bound (le_refl (1:ℝ))

end TetrominoDeposition.Cell.Direction
