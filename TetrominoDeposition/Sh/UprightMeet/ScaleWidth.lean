/-
Le Chen. I10i, P:sh-bar-count V.4. Strict sublinearity pays for the displacement cone.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.ScaleLog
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
open Shells.Diameter (power_width_strict power_width_pos)

variable {S : Scales} {g : ℝ → ℝ} {κ δ C J r : ℝ}

lemma scale_width_power (hS : S.Physical g) (hr : S.t₀ ≤ r) :
    S.W r ≤ (S.R^2 * S.W S.t₀) * r^(2*S.b) := by
  have h₀ := zero_lt_one.trans_le hS.t₀_ge
  have hr' := h₀.trans_le hr
  have hb := hS.a_pos.trans hS.ab
  have hw := power_width_strict hS le_rfl ((one_le_div h₀).mpr hr)
  rw [div_mul_cancel₀ _ h₀.ne'] at hw
  have hq := Real.rpow_le_rpow (div_pos hr' h₀).le
    (div_le_self hr'.le hS.t₀_ge) (by positivity : 0 ≤ 2*S.b)
  calc
    _ ≤ _ := hw
    _ ≤ S.R^2 * r^(2*S.b) * S.W S.t₀ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hq (sq_nonneg _))
        (power_width_pos hS h₀).le
    _ = _ := by ring

lemma scale_extra (hJ : 1 ≤ J) (p : ℕ) (d : ℝ) (hd : 0 ≤ d) :
    C * J^p + d ≤ (C+d) * J^p := by
  rw [add_mul]
  exact add_le_add le_rfl (le_mul_of_one_le_right hd (one_le_pow₀ hJ))

lemma scale_width (hS : S.Physical g) (hκ : κ < 1) (hδ : 0 < δ) (hC : 1 ≤ C) (p : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      let r := T^(1-κ)
      let J := panelLog T r
      S.t₀ ≤ r → 1 ≤ J → (C*J^p+2)*S.W r ≤ δ*r := by
  let D := S.R^2 * S.W S.t₀
  have he := mul_pos (sub_pos.mpr hκ) (show 0 < 1-2*S.b by linarith only [hS.b_lt])
  filter_upwards [eventually_gt_atTop 0,panelLog_pow hκ he ((C+2)*D/δ) p] with T ht hpow
  dsimp only
  intro hr hJ
  let r := T^(1-κ)
  let J := panelLog T r
  have hp : 0 < r := Real.rpow_pos_of_pos ht _
  have hwidth : S.W r ≤ D*r^(2*S.b) := scale_width_power hS hr
  have hq : (C+2)*D*J^p ≤ δ*r^(1-2*S.b) := by
    rw [Real.rpow_mul ht.le,div_mul_eq_mul_div] at hpow
    exact ((div_le_iff₀ hδ).mp hpow).trans_eq (mul_comm _ _)
  calc
    _ ≤ ((C+2)*J^p) * (D*r^(2*S.b)) :=
      mul_le_mul (scale_extra hJ p 2 (by norm_num)) hwidth (power_width_pos hS hp).le
        (mul_nonneg (by linarith only [hC]) (pow_nonneg (zero_le_one.trans hJ) p))
    _ = ((C+2)*D*J^p) * r^(2*S.b) := by ring
    _ ≤ δ*r^(1-2*S.b)*r^(2*S.b) :=
      mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hp.le _)
    _ = δ*r := by rw [mul_assoc,← Real.rpow_add hp,sub_add_cancel,Real.rpow_one]

end TetrominoDeposition.Sh.Upright.Trace.Meet
