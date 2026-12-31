/-
Le Chen. The first absolute moment supplies a linear lower support for the score moment.
Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Fixed
public import Mathlib.Probability.Moments.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : Ω → ℝ} {a q : ℝ}

lemma deficit_mad (hi : Integrable X P) (y : ℝ) :
    (∫ ω, |X ω - (∫ w, X w ∂P)| ∂P) ≤ 2 * ∫ ω, |X ω - y| ∂P := by
  have hx : Integrable (fun ω => X ω - y) P := hi.sub (integrable_const y)
  have hm := norm_integral_le_integral_norm (μ := P) (fun ω => X ω - y)
  simp only [Real.norm_eq_abs,integral_sub hi (integrable_const y),integral_const,
    probReal_univ,one_smul] at hm
  have hp : (∫ ω, |X ω - (∫ w, X w ∂P)| ∂P) ≤
      ∫ ω, |X ω-y| + |y - (∫ w, X w ∂P)| ∂P :=
    integral_mono (hi.sub (integrable_const (∫ w, X w ∂P))).abs
    (hx.abs.add (integrable_const |y - (∫ w, X w ∂P)|))
    (fun ω => abs_sub_le (X ω) y (∫ w, X w ∂P))
  rw [integral_add hx.abs (integrable_const _),integral_const,probReal_univ,one_smul,
    abs_sub_comm y] at hp
  linarith only [hp,hm]

lemma deficit_tangent (ha : 0 ≤ a) (x : ℝ) :
    1-2*q^2 + (1+q)*a*x + q*a*|x| ≤ Real.exp (a*x) := by
  rcases le_total 0 x with hx | hx
  · rw [abs_of_nonneg hx]
    linarith only [Real.quadratic_le_exp_of_nonneg (mul_nonneg ha hx),sq_nonneg (a*x-2*q)]
  · rw [abs_of_nonpos hx]
    linarith only [Real.add_one_le_exp (a*x),sq_nonneg q]

lemma deficit_linear (hi : Integrable X P) (ha : 0 ≤ a)
    (he : Integrable (fun ω => Real.exp (a*X ω)) P) :
    1-2*q^2 + (1+q)*a*(∫ ω, X ω ∂P) + q*a*(∫ ω, |X ω| ∂P) ≤ mgf X P a := by
  have h₁ : Integrable (fun ω => 1-2*q^2+(1+q)*a*X ω) P :=
    (integrable_const (μ := P) (1-2*q^2)).add (hi.const_mul ((1+q)*a))
  have h₂ := hi.abs.const_mul (q*a)
  have h : (∫ ω, 1-2*q^2+(1+q)*a*X ω+q*a*|X ω| ∂P) ≤ mgf X P a :=
    integral_mono (h₁.add h₂) he fun ω => deficit_tangent (q := q) ha (X ω)
  rw [integral_add h₁ h₂,integral_add (integrable_const _) (hi.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at h
  exact h

end TetrominoDeposition.Shells.Selected
