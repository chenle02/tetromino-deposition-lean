/-
Le Chen. T:sh-order, I10i V.2. Absorb the ordinary slab allowance. Book, Chapter 20. Use
S2 with A = 3 and K = 1.
-/
module

public import TetrominoDeposition.Shells.Diameter.ControlScale
public import TetrominoDeposition.Shells.Selected.RallyScales
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter

namespace TetrominoDeposition.Sh.Upright.Trace.Meet

open Shells
open Shells.Variables (Scales)
open Shells.Diameter (control_scale control_noise)

lemma powers {S : Scales} {g : ℝ → ℝ} {κ P η C : ℝ} (hS : S.Physical g)
    (hk : κ ∈ Ioo (0:ℝ) (1/2)) (hP : 1 ≤ P) (he : 0 < η) (hC : 1 ≤ C) (p k : ℕ) :
    ∀ᶠ T : ℝ in atTop,
      let s := T^(1-κ)
      let D := T^P
      let L := 4*Real.log T + Real.log (2+T/s) + Real.log (2+D)
      S.t₀ ≤ s ∧ s ≤ T ∧ 1 ≤ D ∧ 1 ≤ S.W T ∧ 1 ≤ 4*Real.log T ∧
        C*L^k ≤ s ∧ C*L^p ≤ T^η ∧ C*Real.exp (-(4*Real.log T)) ≤ T^(-κ) := by
  have hκ : 0 < 1-κ := by linarith only [hk.2]
  have hA : (1:ℝ) ≤ 3 := by norm_num
  filter_upwards [eventually_ge_atTop C, Selected.Rally.grows hS,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    (tendsto_rpow_atTop hκ).eventually (eventually_ge_atTop S.t₀),
    control_scale le_rfl hP hA hC hκ k, control_scale le_rfl hP hA hC he p]
    with T hc hB hlog hs h₁ h₂
  intro s D L
  have hT := hC.trans hc
  have hT₀ := zero_lt_one.trans_le hT
  have hs' : 1 ≤ s := hS.t₀_ge.trans hs
  have hD : 1 ≤ D := Real.one_le_rpow hT (zero_le_one.trans hP)
  have hq : 0 ≤ T/s := div_nonneg hT₀.le (zero_le_one.trans hs')
  have hl : 0 ≤ L := add_nonneg
    (add_nonneg (by linarith only [hlog] : 0 ≤ 4*Real.log T)
      (Real.log_nonneg (by linarith only [hq] : 1 ≤ 2+T/s)))
    (Real.log_nonneg (by linarith only [hD] : 1 ≤ 2+D))
  have hu : L ≤ (3+1)*Real.log T + Real.log (2+T) + Real.log (2+T^P+1) := by
    have h₃ := Real.log_le_log (by linarith only [hq] : 0 < 2+T/s)
      (add_le_add le_rfl (div_le_self hT₀.le hs'))
    have h₄ := Real.log_le_log (by linarith only [hD] : 0 < 2+D)
      (le_add_of_nonneg_right zero_le_one)
    unfold L
    rw [show (3:ℝ)+1 = 4 by norm_num]
    exact add_le_add (add_le_add le_rfl h₃) h₄
  have hpow (j : ℕ) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hl hu j)
    (zero_le_one.trans hC)
  refine ⟨hs,Real.rpow_le_self_of_one_le hT (sub_le_self _ hk.1.le),hD,
    one_le_pow₀ hB,by linarith only [hlog],(hpow k).trans h₁,(hpow p).trans h₂,?_⟩
  have h₃ := control_noise (A := 3) hT₀ hc
  rw [show (3:ℝ)+1 = 4 by norm_num] at h₃
  exact h₃.trans (Real.rpow_le_rpow_of_exponent_le hT (by linarith only [hk.2]))

end TetrominoDeposition.Sh.Upright.Trace.Meet
