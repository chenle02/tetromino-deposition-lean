/-
Le Chen. The price of changing the terminal site at a second slope. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.ScoreLaw
public import TetrominoDeposition.Ages.BoxOrder
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory Set

namespace TetrominoDeposition.Ages.Diagram

universe v

variable {Ω : Type v} [MeasurableSpace Ω] {X : Diagram Ω}
  {u r w C D δ : ℝ} {y : ℤ}

def price (X : Diagram Ω) (u r w : ℝ) (y : ℤ) (ω : Ω) : ℝ :=
  X.score 0 r w y ω - X.score 0 r u y ω + (w-u)*y -
    (X.score 0 r w 0 ω - X.score 0 r u 0 ω)

lemma price_nonneg (hk : X.KernelInput) (r : ℝ) (hy : 0 ≤ (w-u)*y) :
    ∀ᵐ ω ∂X.law, 0 ≤ X.price u r w y ω := by
  filter_upwards [hk.1] with ω hω
  unfold price
  rcases mul_nonneg_iff.mp hy with ⟨hw,hy'⟩ | ⟨hw,hy'⟩
  · have h := score_order hω.1 0 r (sub_nonneg.mp hw) (show (0:ℤ) ≤ y by exact_mod_cast hy')
    simp only [Int.cast_zero,mul_zero,add_zero] at h
    linarith only [h]
  · have h := score_order hω.1 0 r (sub_nonpos.mp hw) (show y ≤ (0:ℤ) by exact_mod_cast hy')
    simp only [Int.cast_zero,mul_zero,add_zero] at h
    linarith only [h]

lemma price_integrable (X : Diagram Ω) (h : LineInput.{v}) (u r w : ℝ) (y : ℤ) :
    Integrable (X.price u r w y) X.law :=
  (((X.score_integrable h 0 r w y).sub (X.score_integrable h 0 r u y)).add
    (integrable_const ((w-u)*y))).sub
      ((X.score_integrable h 0 r w 0).sub (X.score_integrable h 0 r u 0))

lemma price_mean (X : Diagram Ω) (h : LineInput.{v}) (u r w : ℝ) (y : ℤ) :
    (∫ ω, X.price u r w y ω ∂X.law) = (w-u)*y := by
  have hd (z : ℤ) : Integrable (fun ω => X.score 0 r w z ω - X.score 0 r u z ω) X.law :=
    (X.score_integrable h 0 r w z).sub (X.score_integrable h 0 r u z)
  have hi : Integrable
      (fun ω => X.score 0 r w y ω - X.score 0 r u y ω + (w-u)*y) X.law :=
    (hd y).add (integrable_const _)
  unfold price
  rw [integral_sub hi (hd 0),integral_add (hd y) (integrable_const _),
    integral_sub (X.score_integrable h 0 r w y) (X.score_integrable h 0 r u y),
    integral_sub (X.score_integrable h 0 r w 0) (X.score_integrable h 0 r u 0),
    integral_const,probReal_univ,one_smul,
    (X.score_law h 0 r w y).integral_eq,(X.score_law h 0 r u y).integral_eq]
  ring

lemma price_tail (h : LineInput.{v}) (hk : X.KernelInput) (r : ℝ)
    (hy : 0 ≤ (w-u)*y) (hC : 0 < C) (hD : 0 < D) (hδ : (w-u)*y ≤ (C*D)*δ) :
    X.law.real {ω | C*D < X.price u r w y ω} ≤ δ := by
  have he := mul_meas_ge_le_integral_of_nonneg
    (price_nonneg hk r hy) (X.price_integrable h u r w y) (C*D)
  rw [X.price_mean h u r w y] at he
  refine (measureReal_mono ?_).trans (le_of_mul_le_mul_left (he.trans hδ) (mul_pos hC hD))
  exact fun ω hω => (show C*D < X.price u r w y ω from hω).le

end TetrominoDeposition.Ages.Diagram
