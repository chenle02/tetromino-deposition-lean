/-
Le Chen. The one-site and bin bounds control opposite tails of the normalized minimum.
Book, Chapters 15 and 16.
-/
module

public import TetrominoDeposition.Shells.Selected.Loss
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
  {G Q Z : Ω → ℝ} {τ ρ B C K y : ℝ}

lemma deficit_tail (hB : 0 < B) (hτ : 0 < τ) (hρ : 0 < ρ)
    (hm : Measurable Q) (hg : ∀ X, G X ≤ Q X)
    (hz : ∀ᵐ X ∂μ, -((y-Q X)/B) ≤ Z X)
    (hi : Integrable (fun X => Real.exp (τ*|G X-y|/B)) μ)
    (hu : (∫ X, Real.exp (τ*|G X-y|/B) ∂μ) ≤ C)
    (hj : Integrable (fun X => Real.exp (ρ*Z X)) μ)
    (hv : (∫ X, Real.exp (ρ*Z X) ∂μ) ≤ K) :
    Integrable (fun X => Real.exp (min τ ρ*|(y-Q X)/B|)) μ ∧
      (∫ X, Real.exp (min τ ρ*|(y-Q X)/B|) ∂μ) ≤ C+K := by
  have hd : ∀ᵐ X ∂μ, Real.exp (min τ ρ*|(y-Q X)/B|) ≤
      Real.exp (τ*|G X-y|/B) + Real.exp (ρ*Z X) := by
    filter_upwards [hz] with X hx
    rcases le_total 0 ((y-Q X)/B) with hh | hh
    · refine le_trans ?_ (le_add_of_nonneg_right (Real.exp_pos _).le)
      rw [Real.exp_le_exp,abs_of_nonneg hh,abs_sub_comm (G X),mul_div_assoc]
      exact mul_le_mul (min_le_left _ _)
        (div_le_div_of_nonneg_right ((sub_le_sub_left (hg X) y).trans (le_abs_self _)) hB.le)
        hh hτ.le
    · refine le_trans ?_ (le_add_of_nonneg_left (Real.exp_pos _).le)
      rw [Real.exp_le_exp,abs_of_nonpos hh]
      exact mul_le_mul (min_le_right _ _) hx (neg_nonneg.mpr hh) hρ.le
  have hl : Integrable (fun X => Real.exp (min τ ρ*|(y-Q X)/B|)) μ := by
    refine (hi.add hj).mono' (by fun_prop) ?_
    filter_upwards [hd] with X hX
    rw [Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hX
  refine ⟨hl,(integral_mono_ae hl (hi.add hj) hd).trans ?_⟩
  simp only [Pi.add_apply,integral_add hi hj]
  exact add_le_add hu hv

end TetrominoDeposition.Shells.Selected
