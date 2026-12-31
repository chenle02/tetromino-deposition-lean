/-
Le Chen. T:sh-order, I4a, following SQ1 Q4. Height ratios by splitting the supremum,
Chapter 20. Adapted from Ages/RatioImproveSplit using the least upper bound, without
attainment. Adapted from Sh/Scales/ImproveSplit.lean for the upright bar (move reward 3/4).
-/
module

public import TetrominoDeposition.Sh.UprightScales.Envelope
public import TetrominoDeposition.Ages.RatioImproveSplit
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

lemma real_lub {g : ℝ → ℝ} {L B h : Time → ℝ} {cap : ℝ}
    (he : Upright.Scale.Envelope g L B h cap) (ht : 1 ≤ t) :
    IsLUB ((fun y : ℝ => (1 + L y.toNNReal) * (t/y) ^ (1/8 : ℝ)) '' Icc 1 t)
      (B t.toNNReal) := by
  have ht₀ := zero_le_one.trans ht
  have ht' : 1 ≤ t.toNNReal := by
    simpa only [Real.toNNReal_one] using Real.toNNReal_mono ht
  have hh := (he t.toNNReal ht').2.2.1
  rw [Real.coe_toNNReal _ ht₀] at hh
  constructor
  · rintro _ ⟨r,hr,rfl⟩
    refine hh.1 ⟨r.toNNReal, ⟨?_, Real.toNNReal_mono hr.2⟩, ?_⟩
    · simpa only [Real.toNNReal_one] using Real.toNNReal_mono hr.1
    · simp only [Real.coe_toNNReal _ (zero_le_one.trans hr.1)]
  · intro a ha
    apply hh.2
    rintro _ ⟨r,hr,rfl⟩
    refine ha ⟨r, ⟨by exact_mod_cast hr.1, ?_⟩, ?_⟩
    · have h : (r : ℝ) ≤ t.toNNReal := by exact_mod_cast hr.2
      rwa [Real.coe_toNNReal _ ht₀] at h
    · simp only [Real.toNNReal_coe]

lemma improve_split
    (hK : 1 ≤ K) (hD : 4*K ≤ D) (hsq : (2*K^2)^2 ≤ D)
    (ht : 1 ≤ t) (hs : D*t ≤ s)
    (hb : ∀ x, 1 ≤ x → IsLUB ((fun y : ℝ => (1+F y)*(x/y)^(1/8:ℝ)) '' Icc 1 x) (H x))
    (he : 1 ≤ H t)
    (hlin : H s ≤ K*(s/t)*H t)
    (hfl : ∀ l : ℝ, s ≤ l → l ≤ D*s → F l ≤ 1/(4*K)*(l/t)*H t) :
    2*K*H (D*s) ≤ (D*s/t)*H t := by
  have hK₀ := zero_lt_one.trans_le hK
  have hD₁ : 1 ≤ D := by linarith only [hK,hD]
  have hD₀ := zero_lt_one.trans_le hD₁
  have ht₀ := zero_lt_one.trans_le ht
  have hs₁ := (one_le_mul_of_one_le_of_one_le hD₁ ht).trans hs
  have hs₀ := zero_lt_one.trans_le hs₁
  have he₀ := zero_lt_one.trans_le he
  have hk : 0 < 2*K := by positivity
  rw [← le_div_iff₀' hk]
  apply (hb _ (one_le_mul_of_one_le_of_one_le hD₁ hs₁)).2
  rintro _ ⟨l,hl,rfl⟩
  dsimp only
  rw [le_div_iff₀' hk]
  have hl₀ := zero_lt_one.trans_le hl.1
  rcases le_total l s with hl' | hl'
  · have h : (1+F l)*(s/l)^(1/8:ℝ) ≤ K*(s/t)*H t :=
      ((hb s hs₁).1 ⟨l,⟨hl.1,hl'⟩,rfl⟩).trans hlin
    rw [mul_div_assoc,Real.mul_rpow hD₀.le (div_nonneg hs₀.le hl₀.le),
      mul_left_comm (1+F l)]
    refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left h
      (Real.rpow_nonneg hD₀.le _)) (by positivity : 0 ≤ 2*K)).trans ?_
    calc
      _ = 2*K^2*D^((1:ℝ)/8)*((s/t)*H t) := by ring
      _ ≤ _ := by
        rw [mul_div_assoc D s t,mul_assoc D]
        exact mul_le_mul_of_nonneg_right (ratio_improve_power hD₁ hsq) (by positivity)
  have h₁ : 4*K ≤ (l/t)*H t :=
    hD.trans (((le_div_iff₀ ht₀).mpr (hs.trans hl')).trans
      (le_mul_of_one_le_right (div_pos hl₀ ht₀).le he))
  have h₂ : 4*K*F l ≤ (l/t)*H t := by
    refine (mul_le_mul_of_nonneg_left (hfl l hl' hl.2) (by positivity : 0 ≤ 4*K)).trans_eq ?_
    field_simp
  have h₃ : 2*K*(1+F l) ≤ (l/t)*H t := by
    linarith only [h₁,h₂]
  have hp : (D*s/l)^((1:ℝ)/8) ≤ D*s/l :=
    (Real.rpow_le_rpow_of_exponent_le ((one_le_div hl₀).mpr hl.2)
      (show (1:ℝ)/8 ≤ 1 by norm_num)).trans_eq (Real.rpow_one _)
  rw [← mul_assoc]
  refine (mul_le_mul h₃ hp (by positivity) (by positivity)).trans_eq ?_
  field_simp

end Scalar

end TetrominoDeposition.Sh.UprightScales
