/-
Le Chen. The gain comparison on a fresh extension. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Cell.FreshExtensionSum

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter

namespace TetrominoDeposition.Cell

open Chord Graphical

namespace FreshExtension

variable {i : ℤ} {x m R θ S M : ℝ}

def fee (R θ S : ℝ) (i : ℤ) := weight i * R^2 / (θ*S)^3

lemma fee_nonneg (hθ : 0 < θ) (hs : 0 < S) (R : ℝ) (i : ℤ) :
    0 ≤ fee R θ S i := by unfold fee weight; positivity

lemma charge (hθ : 0 < θ) (hs : 0 < S) (hm : 0 ≤ M)
    (hi : 1+|(i:ℝ)| ≤ R*(1+M)) (x m : ℝ) :
    x ≤ m + θ*S*(1+M) + fee R θ S i * (x-m)^4 := by
  have hb := mul_nonneg (fee_nonneg hθ hs R i) (by positivity : 0 ≤ (x-m)^4)
  by_cases h : x-m ≤ θ*S*(1+M)
  · linarith only [h,hb]
  have h₁ : 0 < x-m := lt_trans (by positivity) (not_le.mp h)
  have h₂ : (1+|(i:ℝ)|)^2 * (θ*S)^3 ≤ R^2 * (x-m)^3 := by
    calc
      _ ≤ (R*(1+M))^2 * (θ*S)^3 := by gcongr
      _ ≤ (R*(1+M))^2 * (θ*S)^3 * (1+M) :=
        le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right hm)
      _ = R^2 * (θ*S*(1+M))^3 := by ring
      _ ≤ _ := by gcongr; exact le_of_not_ge h
  have h₃ : x-m ≤ fee R θ S i * (x-m)^4 := by
    unfold fee weight
    field_simp
    nlinarith only [h₂, mul_le_mul_of_nonneg_right h₂ h₁.le]
  linarith [show 0 < θ*S*(1+M) by positivity]

lemma fee_budget {C A : ℝ} (hθ : 0 < θ) (hs : 0 < S) (R : ℝ) (i : ℤ) :
    fee R θ S i * (C*A⁻¹*S)^4 =
      weight i * ((R^2*C^4/θ^3)*(A⁻¹)^4*S) := by
  unfold fee
  field_simp

end FreshExtension

end TetrominoDeposition.Cell
