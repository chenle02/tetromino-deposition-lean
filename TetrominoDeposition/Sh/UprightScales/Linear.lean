/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Linear bound by splitting the envelope,
Chapter 20. Adapted from Ages/RatioLinear without assuming attainment. Adapted from
Sh/Scales/Linear.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
set_option autoImplicit false

open MeasureTheory Set
open scoped NNReal

namespace TetrominoDeposition.Sh.UprightScales

open Graphical

namespace Scalar

open Ages.Diagram

variable {F H f V : ℝ → ℝ} {D R K t s m l : ℝ}

lemma linear (hK : 0 < K)
    (hb : ∀ x, 1 ≤ x → IsLUB ((fun y : ℝ => (1+F y)*(x/y)^(1/8:ℝ)) '' Icc 1 x) (H x))
    (hH : ∀ x, 1 ≤ x → 1 ≤ H x) (hn : ∀ x, 0 ≤ x → 0 ≤ F x)
    (hu : ∀ t : ℝ, 1 ≤ t → ∀ x : ℝ, 0 ≤ x → F x ≤ 2*K*(1+x/t)*H t)
    (t T : ℝ) (ht : 1 ≤ t) (htT : t ≤ T) :
    H T ≤ (1+4*K)*(T/t)*H t := by
  have ht₀ := zero_lt_one.trans_le ht
  have hT := ht₀.trans_le htT
  have hB := hH t ht
  have hB' := zero_lt_one.trans_le hB
  have hpow {x : ℝ} (hx : 1 ≤ x) : x^((1:ℝ)/8) ≤ x :=
    (Real.rpow_le_rpow_of_exponent_le hx (by norm_num : (1:ℝ)/8 ≤ 1)).trans_eq (Real.rpow_one _)
  apply (hb T (ht.trans htT)).2
  rintro _ ⟨r,hr,rfl⟩
  have hr₀ := zero_lt_one.trans_le hr.1
  dsimp only
  rcases le_total r t with hh|hh
  · rw [show T/r = (T/t)*(t/r) by field_simp, Real.mul_rpow (by positivity) (by positivity),
      mul_left_comm]
    refine mul_le_mul ?_ ((hb t ht).1 ⟨r,⟨hr.1,hh⟩,rfl⟩)
      (mul_nonneg (add_nonneg zero_le_one (hn r hr₀.le)) (by positivity)) (by positivity)
    exact (hpow ((one_le_div ht₀).mpr htT)).trans
      (le_mul_of_one_le_left (by positivity) (by linarith only [hK]))

  have h₁ := hu t ht r hr₀.le
  have h₃ : 1 ≤ r/t := (one_le_div ht₀).mpr hh
  have h₄ : 1+F r ≤ (1+4*K)*(r/t)*H t := by
    linarith only [h₁,one_le_mul_of_one_le_of_one_le h₃ hB,
      mul_le_mul_of_nonneg_left h₃ (mul_pos hK hB').le]
  refine (mul_le_mul h₄ (hpow ((one_le_div hr₀).mpr hr.2))
    (by positivity) (by positivity)).trans_eq ?_
  field_simp

end Scalar

end TetrominoDeposition.Sh.UprightScales
