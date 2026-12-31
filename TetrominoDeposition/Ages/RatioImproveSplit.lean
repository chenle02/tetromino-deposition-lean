/-
Le Chen. Split the running envelope at the start of the improved interval. Book, Chapter 14.
-/
module

public import TetrominoDeposition.Ages.Envelope
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Set

namespace TetrominoDeposition.Ages.Diagram

variable {K D s t : ℝ}

lemma ratio_improve_power (hD : 1 ≤ D) (hsq : (2*K^2)^2 ≤ D) :
    2*K^2*D^((1:ℝ)/8) ≤ D := by
  have hp : D^((1:ℝ)/8) ≤ Real.sqrt D := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hD (by norm_num)
  refine (mul_le_mul (Real.le_sqrt_of_sq_le hsq) hp
    (Real.rpow_nonneg (zero_le_one.trans hD) _) (Real.sqrt_nonneg D)).trans_eq ?_
  rw [← sq,Real.sq_sqrt (zero_le_one.trans hD)]

lemma ratio_improve_split {Ω : Type*} [MeasurableSpace Ω] {X : Diagram Ω} {a c C : ℝ}
    (hK : 1 ≤ K) (hD : 4*K ≤ D) (hsq : (2*K^2)^2 ≤ D)
    (ht : 1 ≤ t) (hs : D*t ≤ s) (hb : X.ScoreBounds a c C) (ha : 0 < a)
    (hlin : X.envelope 0 (1/8) s ≤ K*(s/t)*X.envelope 0 (1/8) t)
    (hfl : ∀ l : ℝ, s ≤ l → l ≤ D*s →
      X.fluct l 0 ≤ 1/(4*K)*(l/t)*X.envelope 0 (1/8) t) :
    2*K*X.envelope 0 (1/8) (D*s) ≤ (D*s/t)*X.envelope 0 (1/8) t := by
  have hu : |(0:ℝ)| ≤ a := (abs_zero (α := ℝ)).le.trans ha.le
  have hK₀ := zero_lt_one.trans_le hK
  have hD₁ : 1 ≤ D := by linarith only [hK,hD]
  have hD₀ := zero_lt_one.trans_le hD₁
  have ht₀ := zero_lt_one.trans_le ht
  have hs₁ := (one_le_mul_of_one_le_of_one_le hD₁ ht).trans hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have he : 1 ≤ X.envelope 0 (1/8) t :=
    (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/8)).trans (envelope_lower hb hu ht)
  have he₀ := zero_lt_one.trans_le he
  obtain ⟨l,hl,heq⟩ := envelope_attained (θ := 1/8) hb hu
    (one_le_mul_of_one_le_of_one_le hD₁ hs₁)
  have hl₀ := zero_lt_one.trans_le hl.1
  rw [heq]
  rcases le_total l s with hl' | hl'
  · have h := (le_envelope (θ := 1/8) hb hu ⟨hl.1,hl'⟩).trans hlin
    rw [mul_div_assoc,Real.mul_rpow hD₀.le (div_nonneg hs₀.le hl₀.le),
      mul_left_comm (1+X.fluct l 0)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (Real.rpow_nonneg hD₀.le _)) (by positivity : 0 ≤ 2*K)).trans ?_
    calc
      _ = 2*K^2*D^((1:ℝ)/8)*((s/t)*X.envelope 0 (1/8) t) := by ring
      _ ≤ _ := by
        rw [mul_div_assoc D s t,mul_assoc D]
        exact mul_le_mul_of_nonneg_right (ratio_improve_power hD₁ hsq) (by positivity)
  have h₁ : 4*K ≤ (l/t)*X.envelope 0 (1/8) t :=
    hD.trans (((le_div_iff₀ ht₀).mpr (hs.trans hl')).trans
      (le_mul_of_one_le_right (div_pos hl₀ ht₀).le he))
  have h₂ : 4*K*X.fluct l 0 ≤ (l/t)*X.envelope 0 (1/8) t := by
    refine (mul_le_mul_of_nonneg_left (hfl l hl' hl.2) (by positivity : 0 ≤ 4*K)).trans_eq ?_
    field_simp
  have h₃ : 2*K*(1+X.fluct l 0) ≤ (l/t)*X.envelope 0 (1/8) t := by
    linarith only [h₁,h₂]
  have hp : (D*s/l)^((1:ℝ)/8) ≤ D*s/l :=
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div hl₀).mpr hl.2)
      (show (1:ℝ)/8 ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  rw [← mul_assoc]
  refine (mul_le_mul h₃ hp (by positivity) (by positivity)).trans_eq ?_
  field_simp

end TetrominoDeposition.Ages.Diagram
