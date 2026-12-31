/-
Le Chen. Iterate the fixed-ratio saving and interpolate across one remaining scale. Book,
Chapter 14.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

namespace TetrominoDeposition.Ages.Diagram

variable {R K t T : ℝ} {f : ℝ → ℝ}

lemma ratio_steps (hR : 1 < R)
    (hs : ∀ s : ℝ, 1 ≤ s → f (R*s) ≤ R*f s/2)
    (ht : 1 ≤ t) (n : ℕ) :
    f (R^n*t) ≤ R^n/2^n * f t := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_assoc,pow_succ']
    refine (hs _ (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR.le) ht)).trans ?_
    refine (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left ih (zero_le_one.trans hR.le)) zero_le_two).trans_eq ?_
    ring

lemma ratio_interpolate {ζ : ℝ} (hK : 1 ≤ K) (hR : 1 < R) (hζ : 0 < ζ) (hp : R^ζ = 2)
    (hh : ∀ s S : ℝ, 1 ≤ s → s ≤ S → f S ≤ K*(S/s)*f s)
    (hs : ∀ s : ℝ, 1 ≤ s → f (R*s) ≤ R*f s/2)
    (ht : 1 ≤ t) (hT : t ≤ T) (hf : 0 < f t) :
    f T/f t ≤ 2*K*(T/t)^(1-ζ) := by
  have ht₀ := zero_lt_one.trans_le ht
  have hT₀ := ht₀.trans_le hT
  have hR₀ := zero_lt_one.trans hR
  have hK₀ := zero_lt_one.trans_le hK
  have hx := div_pos hT₀ ht₀
  obtain ⟨n,hn,hn'⟩ := exists_nat_pow_near ((one_le_div ht₀).mpr hT) hR
  have hpow : (T/t)^ζ ≤ 2 * 2^n := by
    refine (Real.rpow_le_rpow hx.le hn'.le hζ.le).trans_eq ?_
    rw [← Real.rpow_pow_comm hR₀.le,hp,pow_succ']
  have h := hh (R^n*t) T (one_le_mul_of_one_le_of_one_le (one_le_pow₀ hR.le) ht)
    ((le_div_iff₀ ht₀).mp hn)
  calc
    _ ≤ K*(T/t)/2^n := by
      rw [div_le_iff₀ hf]
      refine h.trans ((mul_le_mul_of_nonneg_left (ratio_steps hR hs ht n)
        (by positivity)).trans_eq ?_)
      field_simp
    _ ≤ _ := by
      rw [Real.rpow_sub hx,Real.rpow_one,← mul_div_assoc (2*K),
        div_le_div_iff₀ (by positivity) (Real.rpow_pos_of_pos hx _)]
      refine (mul_le_mul_of_nonneg_left hpow (mul_nonneg hK₀.le hx.le)).trans_eq ?_
      ring

lemma ratio_iterate (hK : 1 ≤ K) (hR : 2 ≤ R) :
    ∃ ζ A : ℝ, 0 < ζ ∧ 1 < A ∧ ∀ f : ℝ → ℝ,
      (∀ s S : ℝ, 1 ≤ s → s ≤ S → f S ≤ K*(S/s)*f s) →
      (∀ s : ℝ, 1 ≤ s → f (R*s) ≤ R*f s/2) →
      ∀ t T : ℝ, 1 ≤ t → t ≤ T → 0 < f t →
        f T/f t ≤ 2*K*(T/t)^(1-ζ) ∧ (A ≤ T/t → f T/f t ≤ T/t) := by
  have hR₁ := one_lt_two.trans_le hR
  have hB : 1 < 2*K := by linarith only [hK]
  have hB₀ := zero_lt_one.trans hB
  let ζ := Real.log 2 / Real.log R
  have hζ : 0 < ζ := div_pos (Real.log_pos one_lt_two) (Real.log_pos hR₁)
  have hp : R^ζ = 2 :=
    (Real.mul_log_eq_log_iff (zero_lt_one.trans hR₁) zero_lt_two).mp
      (div_mul_cancel₀ _ (Real.log_pos hR₁).ne')
  refine ⟨ζ,(2*K)^ζ⁻¹,hζ,Real.one_lt_rpow hB (inv_pos.mpr hζ),?_⟩
  intro f hh hs t T ht hT hf
  have hb := ratio_interpolate hK hR₁ hζ hp hh hs ht hT hf
  refine ⟨hb,fun ha => hb.trans ?_⟩
  have hx := div_pos ((zero_lt_one.trans_le ht).trans_le hT) (zero_lt_one.trans_le ht)
  have hle := Real.rpow_le_rpow (Real.rpow_nonneg hB₀.le _) ha hζ.le
  rw [Real.rpow_inv_rpow hB₀.le hζ.ne'] at hle
  rw [Real.rpow_sub hx,Real.rpow_one]
  exact (mul_le_mul_of_nonneg_right hle (div_pos hx (Real.rpow_pos_of_pos hx ζ)).le).trans_eq
    (mul_div_cancel₀ _ (Real.rpow_pos_of_pos hx ζ).ne')

end TetrominoDeposition.Ages.Diagram
