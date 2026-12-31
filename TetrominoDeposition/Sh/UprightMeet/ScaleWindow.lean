/-
Le Chen. I10i, P:sh-bar-count V.4. Uniform bounds for every pair in the admitted cone.
Book, Chapters 16 and 20.
-/
module

public import TetrominoDeposition.Sh.UprightMeet.ScaleLoss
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
open Shells.Diameter (power_width_mono)

variable {S : Scales} {g : ℝ → ℝ} {κ δ C C' C'' : ℝ}

lemma scale_window (hS : S.Physical g) (hκ : κ ∈ Ioo (0:ℝ) (1/2))
    (hδ : 0 < δ) (hC : 1 ≤ C) (hC' : 1 ≤ C') (hC'' : 1 ≤ C'') (p P k m : ℕ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ T : ℝ in atTop,
      let r := T^(1-κ)
      let L := S.B (T^(1-κ/2))
      let J := 4*Real.log T + Real.log (2+T/r) + Real.log (2+1)
      let A := C*J^p
      S.t₀ ≤ r ∧ r ≤ T ∧ S.W r ≤ S.W T ∧ 1 ≤ 4*Real.log T ∧
      C * J^P ≤ r ∧ 0 ≤ A ∧ (A+2)*S.W r ≤ δ*r ∧
      ∀ i j : ℤ, |(i:ℝ)| ≤ S.W r → |(j:ℝ)-i| ≤ (A+2)*S.W r →
        let U := Interior.allowance S T 0 (4*Real.log T) r i j
        C'*U^k ≤ r ∧
        A*S.B r + (1+1/8)*(C'' * S.B r * (1+|(j:ℝ)-i| / S.W r)^m) +
          C' * S.errB r * U^k ≤ L - T^ε := by
  have hk : κ < 1 := by linarith only [hκ.2]
  have hd := sub_pos.mpr hk
  have he := mul_pos (half_pos hκ.1) hS.a_pos
  refine ⟨_,half_pos he,?_⟩
  filter_upwards [Selected.Rally.window hS hκ zero_lt_one,
    (tendsto_rpow_atTop hd).eventually (eventually_ge_atTop S.t₀),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop 1),
    scale_width hS hk hδ hC p,panelLog_pow hk hd C P,panelLog_pow hk hd C' k,
    panelLog_pow hk he (6*S.R*C) p,
    panelLog_pow hk he (6*S.R*((1+1/8)*C''*(C+3)^m)) (p*m),
    panelLog_pow hk he (6*S.R*C') k] with T hwin hr ht hw hp hk' h₁ h₂ h₃
  obtain ⟨hT,_,_,_,_,hsep,hslack⟩ := hwin
  have hlog : 1 ≤ 4*Real.log T := by linarith only [ht]
  have hrt := Real.rpow_le_self_of_one_le hT (show 1-κ ≤ 1 by linarith only [hκ.1])
  have ht₀ := zero_lt_one.trans_le hT
  have hr₀ := Real.rpow_pos_of_pos ht₀ (1-κ)
  have hJ := panelLog_one hlog ht₀ hr₀
  refine ⟨hr,hrt,power_width_mono hS hr₀ hrt,hlog,hp,
    mul_nonneg (zero_le_one.trans hC) (pow_nonneg (zero_le_one.trans hJ) p),hw hr hJ,?_⟩
  intro i j hi hj
  have hu := scale_allowance (j := j) hS hr hrt hlog hi
  refine ⟨(mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hu.1 hu.2 k)
    (zero_le_one.trans hC')).trans hk',?_⟩
  exact scale_loss hS hr hJ hC' hC'' hu hj hsep hslack h₁ h₂ h₃

end TetrominoDeposition.Sh.Upright.Trace.Meet
