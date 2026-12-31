module

public import TetrominoDeposition.Cell.DirectionExp

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter Function
open scoped ENNReal NNReal Topology

namespace TetrominoDeposition.Cell.Direction

open Graphical Shells.Variables

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {C c B L : ℝ}

/-- A common coefficient for the first moment and the square root of the
second. All constants are independent of the probability space. -/
lemma moment_bounds (hC : 0 < C) (hc : 0 < c) (hb : 0 < B)
    (hm : AEMeasurable X P) (hn : ∀ ω, 0 ≤ X ω)
    (ht : ∀ z : ℝ, 1 ≤ z → P.real {ω | z * B < X ω} ≤ C * Real.exp (-(c*z)))
    (hL : (C + Real.exp c + 1) / (c/2) ≤ L)
    (hL' : 2 * (C + Real.exp c + 1) / (c/2)^2 ≤ L^2) :
    (∫ ω, X ω ∂P) ≤ L * B ∧ Integrable (fun ω => X ω ^ 2) P ∧
      (∫ ω, X ω ^ 2 ∂P) ≤ (L*B)^2 := by
  let d := c/2
  have hd : 0 < d := half_pos hc
  let E := fun ω => Real.exp (d * (X ω / B))
  have ht' (z : ℝ) (hz : 1 ≤ z) :
      P.real {ω | z < X ω / B} ≤ C * Real.exp (-(c*z)) := by
    simp only [lt_div_iff₀ hb]
    exact ht z hz
  obtain ⟨he,he'⟩ := exp_moment hC hc (hm.div_const B)
    (fun ω => div_nonneg (hn ω) hb.le) ht'
  change Integrable E P at he
  change (∫ ω, E ω ∂P) ≤ _ at he'
  have one (ω : Ω) : X ω ≤ B/d * E ω := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd]
    have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (d*(X ω/B))) hb.le
    rw [show B * (d*(X ω/B)+1) = X ω*d+B by field_simp] at h
    exact (le_add_of_nonneg_right hb.le).trans h
  have two (ω : Ω) : X ω ^ 2 ≤ (2*B^2/d^2) * E ω := by
    have h := Real.pow_div_factorial_le_exp _
      (mul_nonneg hd.le (div_nonneg (hn ω) hb.le)) 2
    norm_num at h
    have h' := mul_le_mul_of_nonneg_left h (show 0 ≤ 2*B^2/d^2 by positivity)
    convert h' using 1
    field_simp
  have hi : Integrable X P := (he.const_mul (B/d)).mono' hm.aestronglyMeasurable
    (Eventually.of_forall fun ω => by simpa only [Real.norm_of_nonneg (hn ω)] using one ω)
  have hi' : Integrable (fun ω => X ω ^ 2) P :=
    (he.const_mul (2*B^2/d^2)).mono' (hm.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall fun ω => by
        simpa only [Real.norm_of_nonneg (sq_nonneg (X ω))] using two ω)
  refine ⟨(integral_mono hi (he.const_mul (B/d)) one).trans ?_,hi',
    (integral_mono hi' (he.const_mul (2*B^2/d^2)) two).trans ?_⟩
  · rw [integral_const_mul]
    refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ B/d)).trans ?_
    convert mul_le_mul_of_nonneg_right hL hb.le using 1
    unfold d
    ring
  · rw [integral_const_mul,mul_pow]
    refine (mul_le_mul_of_nonneg_left he' (by positivity : 0 ≤ 2*B^2/d^2)).trans ?_
    convert mul_le_mul_of_nonneg_right hL' (sq_nonneg B) using 1
    unfold d
    ring

end TetrominoDeposition.Cell.Direction
