/-
Le Chen. I10i, P:sh-bar-count V.4. Envelope for both cost logarithms. Book, Chapters 16
and 20.
-/
module

public import TetrominoDeposition.Shells.Interior.SlabCost
public import TetrominoDeposition.Shells.Diameter.ControlScale
public import TetrominoDeposition.Shells.Selected.RallyWindow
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
open Shells.Diameter (control_scale power_width_pos power_width_mono)

variable {S : Scales} {g : ℝ → ℝ} {κ e T r : ℝ}

/-- A bound using only the first endpoint of the priced passage. -/
def panelLog (T r : ℝ) : ℝ :=
  4*Real.log T + Real.log (2+T/r) + Real.log (2+1)

lemma panelLog_one (hT : 1 ≤ 4*Real.log T) (ht : 0 < T) (hr : 0 < r) :
    1 ≤ panelLog T r := by
  have h₁ := Real.log_nonneg (show 1 ≤ 2+T/r by linarith only [div_pos ht hr])
  have h₂ := Real.log_nonneg (show (1:ℝ) ≤ 2+1 by norm_num)
  unfold panelLog
  exact (hT.trans (le_add_of_nonneg_right h₁)).trans (le_add_of_nonneg_right h₂)

lemma panelLog_pow (hκ : κ < 1) (he : 0 < e) (D : ℝ) (p : ℕ) :
    ∀ᶠ T : ℝ in atTop, D * panelLog T (T^(1-κ)) ^ p ≤ T^e := by
  have h := control_scale (K := 1) (J := 1) (A := 3) le_rfl le_rfl
    (by norm_num) (le_max_left 1 D) he p
  filter_upwards [h,eventually_ge_atTop 1,Real.tendsto_log_atTop.eventually
    (eventually_ge_atTop 1)] with T hpow hT hlog
  have ht := zero_lt_one.trans_le hT
  have hr := Real.one_le_rpow hT (sub_nonneg.mpr hκ.le)
  have hr' := zero_lt_one.trans_le hr
  have hJ := panelLog_one (by linarith only [hlog]) ht hr'
  have h₁ := Real.log_le_log (by positivity : 0 < 2+T/T^(1-κ))
    (add_le_add_right (div_le_self ht.le hr) 2)
  have h₂ := Real.log_le_log (by norm_num : (0:ℝ) < 2+1)
    (show 2+1 ≤ 2+T+1 by linarith only [hT])
  rw [Real.rpow_one,show (3:ℝ)+1 = 4 by norm_num] at hpow
  refine le_trans (mul_le_mul (le_max_right 1 D) (pow_le_pow_left₀
    (zero_le_one.trans hJ) ?_ p) (pow_nonneg (zero_le_one.trans hJ) p)
    (zero_le_one.trans (le_max_left 1 D))) hpow
  unfold panelLog
  exact add_le_add (add_le_add le_rfl h₁) h₂

lemma scale_allowance (hS : S.Physical g) (hr : S.t₀ ≤ r) (hrt : r ≤ T)
    (hlog : 1 ≤ 4*Real.log T) {i j : ℤ} (hi : |(i:ℝ)| ≤ S.W r) :
    Interior.allowance S T 0 (4*Real.log T) r i j ∈ Icc 0 (panelLog T r) := by
  have hr' := hS.t₀_ge.trans hr
  have hp := zero_lt_one.trans_le hr'
  have ht := hp.trans_le hrt
  have hw := power_width_pos hS ht
  have hx := (min_le_left |(i:ℝ)| |(j:ℝ)|).trans (hi.trans (power_width_mono hS hp hrt))
  have hy := div_nonneg (le_min (abs_nonneg (i:ℝ)) (abs_nonneg (j:ℝ))) hw.le
  unfold Interior.allowance Scales.errW panelLog
  rw [max_eq_right hr',max_eq_right (hr.trans hrt),sub_zero,sub_zero]
  constructor
  · exact add_nonneg (add_nonneg (zero_le_one.trans hlog)
      (Real.log_nonneg (by linarith only [div_pos ht hp])))
      (Real.log_nonneg (by linarith only [hy]))
  · exact add_le_add le_rfl (Real.log_le_log (by linarith only [hy])
      (add_le_add_right ((div_le_one hw).mpr hx) 2))

end TetrominoDeposition.Sh.Upright.Trace.Meet
