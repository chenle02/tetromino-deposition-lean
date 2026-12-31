/-
Le Chen. Absorb the logarithmic cost of the ordinary interval estimate. Book, Chapter 16.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open Filter

namespace TetrominoDeposition.Shells.Diameter

variable {C K J A e M : ℝ}

lemma control_logs (hK : 1 ≤ K) (hJ : 1 ≤ J) (hA : 1 ≤ A) (hM : 3+K ≤ M) :
    (A+1)*Real.log M + Real.log (2+M) + Real.log (2+M^J+K) ∈
      Set.Icc 0 ((A+J+4)*Real.log M) := by
  have h₂ : 2 ≤ M := by linarith only [hK,hM]
  have h₁ := one_le_two.trans h₂
  have h₀ := zero_lt_one.trans_le h₁
  have hd := Real.one_le_rpow h₁ (zero_le_one.trans hJ)
  have hd₀ := zero_lt_one.trans_le hd
  constructor
  · exact add_nonneg (add_nonneg (mul_nonneg (by linarith only [hA]) (Real.log_nonneg h₁))
      (Real.log_nonneg (by linarith only [h₂])))
      (Real.log_nonneg (by linarith only [hK,hd]))
  have h₃ : 2 + M ≤ M * M := by
    linarith only [h₂,mul_le_mul_of_nonneg_left h₂ h₀.le]
  have h₄ : 2 + M^J + K ≤ M^J * M := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hM hd₀.le)
    linarith only [mul_le_mul_of_nonneg_right hd (show 0 ≤ 2+K by linarith only [hK])]
  have h₅ := Real.log_le_log (by linarith only [h₂]) h₃
  have h₆ := Real.log_le_log (by linarith only [hK,hd]) h₄
  rw [Real.log_mul h₀.ne' h₀.ne'] at h₅
  rw [Real.log_mul hd₀.ne' h₀.ne',Real.log_rpow h₀] at h₆
  linarith only [h₅,h₆]

lemma control_scale (hK : 1 ≤ K) (hJ : 1 ≤ J) (hA : 1 ≤ A)
    (hC : 1 ≤ C) (he : 0 < e) (n : ℕ) :
    ∀ᶠ M : ℝ in atTop,
      C*((A+1)*Real.log M + Real.log (2+M) + Real.log (2+M^J+K))^n ≤ M^e := by
  have hC₀ := zero_lt_one.trans_le hC
  have hp := mul_pos hC₀ (pow_pos (show 0 < A+J+4 by linarith only [hA,hJ]) n)
  have hf := (isLittleO_log_rpow_rpow_atTop (n:ℝ) he).bound (one_div_pos.mpr hp)
  filter_upwards [eventually_ge_atTop (3+K),hf] with M hM h
  have h₁ : 1 ≤ M := by linarith only [hK,hM]
  have h₀ := zero_le_one.trans h₁
  obtain ⟨hl,hu⟩ := control_logs hK hJ hA hM
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu n) hC₀.le).trans ?_
  rw [mul_pow,← mul_assoc]
  simp only [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (Real.log_nonneg h₁) n),
    abs_of_nonneg (Real.rpow_nonneg h₀ _),Real.rpow_natCast,one_div,le_inv_mul_iff₀ hp] at h
  exact h

lemma control_noise (hM : 0 < M) (hc : C ≤ M) :
    C * Real.exp (-((A+1)*Real.log M)) ≤ M^(-A) := by
  refine (mul_le_mul_of_nonneg_right hc (Real.exp_pos _).le).trans_eq ?_
  rw [Real.rpow_def_of_pos hM]
  calc
    _ = Real.exp (Real.log M) * Real.exp (-((A+1)*Real.log M)) := by rw [Real.exp_log hM]
    _ = _ := by rw [← Real.exp_add]; congr 1; ring

end TetrominoDeposition.Shells.Diameter
