/-
Le Chen. Two derivatives of the Gaussian change of density. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Endgame.CurvatureTarget
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Endgame.Curvature

open Graphical Cell

def kernel (g a b p : ℝ) := g * Real.exp (a*p - b*p^2/2)

def kernel₁ (g a b p : ℝ) := kernel g a b p * (a - b*p)

def kernel₂ (g a b p : ℝ) := kernel g a b p * ((a - b*p)^2 - b)

def guardExp (g a b : ℝ) := |g| * (2 * Real.exp (3 * (|a|+|b|)))

lemma kernel_deriv (g a b p : ℝ) : HasDerivAt (kernel g a b) (kernel₁ g a b p) p := by
  have h := (((hasDerivAt_id' p).const_mul a).sub
    ((((hasDerivAt_id' p).pow 2).const_mul b).div_const 2)).exp.const_mul g
  convert h using 1
  · rfl
  unfold kernel₁ kernel
  simp only [Pi.sub_apply, Pi.pow_apply]
  ring

lemma kernel₁_deriv (g a b p : ℝ) : HasDerivAt (kernel₁ g a b) (kernel₂ g a b p) p := by
  have h := (kernel_deriv g a b p).mul
    (((hasDerivAt_id' p).const_mul b).const_sub a)
  convert h using 1
  · rfl
  unfold kernel₂ kernel₁
  ring

lemma kernel_bounds (g a b p : ℝ) (hp : |p| ≤ 1) :
    ‖kernel g a b p‖ ≤ guardExp g a b ∧ ‖kernel₁ g a b p‖ ≤ guardExp g a b ∧
    ‖kernel₂ g a b p‖ ≤ guardExp g a b := by
  let A := |a| + |b|
  let E := Real.exp A
  have ha : 0 ≤ A := by unfold A; positivity
  have he : 1 ≤ E := Real.one_le_exp ha
  have he' : A ≤ E := by linarith only [Real.add_one_le_exp A]
  have ha₁ : |a - b*p| ≤ E := by
    apply le_trans (abs_sub _ _) <| le_trans _ he'
    rw [abs_mul]
    exact add_le_add le_rfl (mul_le_of_le_one_right (abs_nonneg _) hp)
  have ha₂ : |(a - b*p)^2 - b| ≤ 2 * E^2 := by
    refine (abs_sub _ _).trans ?_
    rw [abs_pow]
    have hb : |b| ≤ E := (le_add_of_nonneg_left (abs_nonneg _)).trans he'
    nlinarith only [hb, he, pow_le_pow_left₀ (abs_nonneg _) ha₁ 2]
  have he₁ : Real.exp (a*p - b*p^2/2) ≤ E := by
    apply Real.exp_le_exp.mpr
    have h₁ : a*p ≤ |a| := by
      apply (le_abs_self _).trans
      rw [abs_mul]
      exact mul_le_of_le_one_right (abs_nonneg a) hp
    have h₂ : |b*p^2| ≤ |b| := by
      rw [abs_mul, abs_pow]
      exact mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) hp)
    unfold A
    linarith only [h₁, h₂, neg_le_abs (b*p^2), abs_nonneg b]
  have hg : guardExp g a b = |g| * E * (2 * E^2) := by
    change |g| * (2 * Real.exp (3*A)) = _
    rw [show (3:ℝ)*A = (3:ℕ)*A by norm_num, Real.exp_natCast_mul]
    unfold E
    ring
  rw [hg]
  have h₀ : ‖kernel g a b p‖ ≤ |g| * E := by
    rw [kernel, Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left he₁ (abs_nonneg _)
  refine ⟨h₀.trans (le_mul_of_one_le_right (by positivity) (by nlinarith)), ?_, ?_⟩
  · rw [kernel₁, norm_mul, Real.norm_eq_abs (a-b*p)]
    exact mul_le_mul h₀ (ha₁.trans (by nlinarith)) (abs_nonneg _) (by positivity)
  · rw [kernel₂, norm_mul, Real.norm_eq_abs ((a-b*p)^2-b)]
    exact mul_le_mul h₀ ha₂ (abs_nonneg _) (by positivity)

end TetrominoDeposition.Endgame.Curvature
