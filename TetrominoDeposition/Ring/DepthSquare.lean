/-
Le Chen. A second moment bound for the largest search depth. Book, Chapter 7.
-/
module

public import TetrominoDeposition.Ring.SpreadTarget
public import Mathlib.Tactic.Linarith
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Ring

open Graphical

lemma depth_square_le {x b : ℝ} (hx : 0 ≤ x) (hb : 0 ≤ b) :
    x^2 ≤ b^2 + (2*b+2) * Real.exp (x-b) := by
  rcases le_total x b with he|he
  · exact (pow_le_pow_left₀ hx he 2).trans (le_add_of_nonneg_right (by positivity))
  have ht : x-b ≤ Real.exp (x-b) := (le_add_of_nonneg_right zero_le_one).trans
    (Real.add_one_le_exp _)
  have hu : (x-b)^2 ≤ 2 * Real.exp (x-b) := by
    linarith [Real.quadratic_le_exp_of_nonneg (sub_nonneg.mpr he)]
  linarith [mul_le_mul_of_nonneg_left ht hb]

/-- A one-sided exponential moment bounds the second moment directly.
For x above b, use both the linear and quadratic terms of the exponential. -/
lemma depth_square {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {D : Ω → ℝ} {b : ℝ} (hb : 0 ≤ b) (hd : ∀ ω, 0 ≤ D ω)
    (hi : Integrable (fun ω => D ω ^ 2) P)
    (hm : Integrable (fun ω => Real.exp (D ω)) P)
    (he : (∫ ω, Real.exp (D ω) ∂P) ≤ Real.exp b) :
    (∫ ω, D ω ^ 2 ∂P) ≤ (b + Real.sqrt 2)^2 := by
  have ht := (hm.div_const (Real.exp b)).const_mul (2*b+2)
  refine (integral_mono (g := fun ω => b^2 + (2*b+2) * (Real.exp (D ω) / Real.exp b)) hi ((integrable_const (b^2)).add ht) ?_).trans ?_
  · intro ω
    have ha := depth_square_le (hd ω) hb
    rw [Real.exp_sub] at ha
    exact ha
  rw [integral_add (integrable_const _) ht,integral_const,probReal_univ,one_smul,
    integral_const_mul,integral_div]
  have hr : 1 ≤ Real.sqrt 2 := Real.le_sqrt (by norm_num) (by norm_num) |>.mpr (by norm_num)
  have hq := (div_le_one (Real.exp_pos _)).mpr he
  nlinarith [mul_le_mul_of_nonneg_left hq (show 0 ≤ 2*b+2 by positivity),
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

end TetrominoDeposition.Ring
