/-
Le Chen. I10i, P:sh-bar-count V.4. Budget the range, shape and cost terms. Book, Chapters
16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.ScaleWidth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Shells
open Shells.Variables (Scales)
open Shells.Diameter (power_width_pos)

variable {S : Scales} {g : ℝ → ℝ} {r e T L D J U z R H C C' C'' : ℝ}
  {p k m : ℕ}

private lemma sixth (hR : 0 < R) (hH : 0 < H) (hsep : T^e * H ≤ L*R)
    (hc : 6*R*D*J^p ≤ T^e) : D*J^p*H ≤ L/6 := by
  apply le_of_mul_le_mul_right _ hR
  have h := (mul_le_mul_of_nonneg_right hc hH.le).trans hsep
  linarith only [h]

lemma scale_loss (hS : S.Physical g) (hr : S.t₀ ≤ r) (hJ : 1 ≤ J)
    (hC' : 1 ≤ C') (hC'' : 1 ≤ C'') (hu : U ∈ Icc 0 J)
    (hz : |z| ≤ (C*J^p+2)*S.W r)
    (hsep : T^e*S.B r ≤ L*S.R) (hslack : T^(e/2)+2*(L/4) ≤ L)
    (h₁ : 6*S.R*C*J^p ≤ T^e)
    (h₂ : 6*S.R*((1+1/8)*C''*(C+3)^m)*J^(p*m) ≤ T^e)
    (h₃ : 6*S.R*C'*J^k ≤ T^e) :
    C*J^p*S.B r + (1+1/8)*(C''*S.B r*(1+|z|/S.W r)^m) +
      C'*S.errB r*U^k ≤ L - T^(e/2) := by
  have hr' := zero_lt_one.trans_le (hS.t₀_ge.trans hr)
  have hB := hS.pos _ hr'
  have hW := power_width_pos hS hr'
  have hR := zero_lt_one.trans_le hS.R_ge
  have h₄ : 1+|z|/S.W r ≤ (C+3)*J^p := by
    have hd := (div_le_iff₀ hW).mpr hz
    linarith only [hd,scale_extra (C := C) hJ p 3 (by norm_num)]
  have h₅ : (1+1/8)*(C''*S.B r*(1+|z|/S.W r)^m) ≤ L/6 := by
    have hbase := add_nonneg zero_le_one (div_nonneg (abs_nonneg z) hW.le)
    have hw := pow_le_pow_left₀ hbase h₄ m
    calc
      _ ≤ (1+1/8)*(C''*S.B r*((C+3)*J^p)^m) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hw
          (mul_nonneg (zero_le_one.trans hC'') hB.le)) (by norm_num)
      _ = ((1+1/8)*C''*(C+3)^m)*J^(p*m)*S.B r := by
        rw [mul_pow,← pow_mul]
        ring
      _ ≤ _ := sixth hR hB hsep h₂
  have h₆ : C'*S.errB r*U^k ≤ L/6 := by
    rw [Scales.errB,max_eq_right hr,mul_right_comm]
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 k) (zero_le_one.trans hC'))
      hB.le).trans (sixth hR hB hsep h₃)
  linarith only [hslack,sixth hR hB hsep h₁,h₅,h₆]

end TetrominoDeposition.Sh.Upright.Trace.Meet
