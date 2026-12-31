/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Uniform improvement from an interval of small
deviation, Chapter 20. Adapted from Ages/RatioImprove for a possibly unattained supremum.
Adapted from Sh/Scales/Improve.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.ImproveSplit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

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

lemma improve (hK : 1 ≤ K)
    (hb : ∀ x, 1 ≤ x → IsLUB ((fun y : ℝ => (1+F y)*(x/y)^(1/8:ℝ)) '' Icc 1 x) (H x))
    (hH : ∀ x, 1 ≤ x → 1 ≤ H x)
    (hlin : ∀ t T : ℝ, 1 ≤ t → t ≤ T → H T ≤ K*(T/t)*H t) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ D₀ : ℝ, 2 ≤ D₀ ∧ ∀ D : ℝ, D₀ ≤ D → ∀ U : ℝ, 1 ≤ U →
      ∃ R : ℝ, 2 ≤ R ∧
      ((∀ t : ℝ, 1 ≤ t → ∃ m : ℝ, 1 ≤ m ∧ m ≤ U ∧ ∀ l : ℝ, D^2*m*t ≤ l →
        l ≤ D^3*m*t → F l ≤ ε*(l/t)*H t) →
      ∀ t : ℝ, 1 ≤ t → H (R*t) ≤ R*H t/2) := by
  have hK₀ := zero_lt_one.trans_le hK
  have hK₂ : 2 ≤ 4*K := by linarith only [hK]
  refine ⟨1/(4*K),by positivity,max (4*K) ((2*K^2)^2),
    hK₂.trans (le_max_left _ _),?_⟩
  intro D hD U hU
  obtain ⟨hd,hsq⟩ := max_le_iff.mp hD
  have hD₂ := hK₂.trans hd
  have hD₁ := one_le_two.trans hD₂
  have hD₀ := zero_lt_one.trans_le hD₁
  let R := D^3*U
  have hR : 2 ≤ R := hD₂.trans ((le_self_pow₀ hD₁ (by decide : 3 ≠ 0)).trans
    (le_mul_of_one_le_right (by positivity) hU))
  refine ⟨R,hR,?_⟩
  intro hfl t ht
  obtain ⟨m,hm,hmU,hl⟩ := hfl t ht
  have ht₀ := zero_lt_one.trans_le ht
  let s := D^2*m*t
  have hs : D*t ≤ s := mul_le_mul_of_nonneg_right
    ((le_self_pow₀ hD₁ two_ne_zero).trans (le_mul_of_one_le_right (sq_nonneg D) hm)) ht₀.le
  have hts := (le_mul_of_one_le_left ht₀.le hD₁).trans hs
  have hs₁ := ht.trans hts
  have he : D^3*m*t = D*s := by rw [pow_succ',mul_assoc D _ m,mul_assoc D _ t]
  rw [he] at hl
  have hw := improve_split hK hd hsq ht hs hb (hH t ht) (hlin t s ht hts) hl
  have hxs : D*s ≤ R*t := by
    rw [← he]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmU (by positivity)) ht₀.le
  have hx := one_le_mul_of_one_le_of_one_le hD₁ hs₁
  have hx₀ := zero_lt_one.trans_le hx
  have hR₀ := zero_lt_two.trans_le hR
  refine (hlin (D*s) (R*t) hx hxs).trans ?_
  calc
    _ = (R*t/(D*s))*(2*K*H (D*s))/2 := by ring
    _ ≤ (R*t/(D*s))*(D*s/t*H t)/2 :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hw (by positivity)) zero_le_two
    _ = _ := by field_simp

end Scalar

end TetrominoDeposition.Sh.UprightScales
