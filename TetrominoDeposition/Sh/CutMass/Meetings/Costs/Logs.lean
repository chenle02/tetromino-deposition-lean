/- Le Chen. V.2. One spatial window for the original path and every suffix. The logarithmic
comparison follows Shells.Diameter.control_logs and control_scale, here for real powers and an
arbitrary tail exponent. -/
module

public import TetrominoDeposition.Sh.CutMass.MeetingsTarget
public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical

namespace TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs

open Graphical Shells Anchor
open Shells.Variables (Scales)
open Sh.SlabCost (cost)

open Shells.Diameter

variable {α D β T : ℝ}

/-- The same budget as in FreeMotion, with the enlarged spatial window. -/
def ell (α D β T : ℝ) :=
  α * Real.log T + Real.log (2 + T/T^β) + Real.log (2+T^(D+1))

lemma logs (hα : 0 < α) (hD : 1 ≤ D) (hβ : 0 < β) :
    ∀ᶠ T : ℝ in atTop, 1 ≤ α*Real.log T ∧
      ell α D β T ∈ Icc 1 ((α+D+4)*Real.log T) := by
  filter_upwards [eventually_ge_atTop 3,
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1/α))] with T hT hy
  have h₁ : 1 ≤ T := by linarith
  have ht : 0 < T := zero_lt_one.trans_le h₁
  have hy' : 1 ≤ α*Real.log T := (div_le_iff₀' hα).mp hy
  have h₂ := Real.one_le_rpow h₁ (by linarith : 0 ≤ D+1)
  have hd := zero_lt_one.trans_le h₂
  have hs := Real.one_le_rpow h₁ hβ.le
  have hh := div_nonneg ht.le (zero_le_one.trans hs)
  refine ⟨hy',?_,?_⟩
  · unfold ell
    exact (hy'.trans (le_add_of_nonneg_right (Real.log_nonneg (by linarith)))).trans
      (le_add_of_nonneg_right (Real.log_nonneg (by linarith)))
  have h₃ : 2 + T/T^β ≤ T*T := by
    linarith only [hT,div_le_self ht.le hs,mul_le_mul_of_nonneg_right hT ht.le]
  have h₄ : 2 + T^(D+1) ≤ T^(D+1)*T := by
    linarith only [h₂,mul_le_mul_of_nonneg_left hT hd.le]
  have h₅ := Real.log_le_log (by linarith only [hh]) h₃
  have h₆ := Real.log_le_log (by linarith only [h₂]) h₄
  rw [Real.log_mul ht.ne' ht.ne'] at h₅
  rw [Real.log_mul hd.ne' ht.ne',Real.log_rpow ht] at h₆
  unfold ell
  linarith only [h₅,h₆]

lemma absorb (hα : 0 < α) (hD : 1 ≤ D) (hβ : 0 < β)
    {A b e : ℝ} (hA : 0 < A) (hb : 0 ≤ b) (he : 0 < e) :
    ∀ᶠ T : ℝ in atTop, A * ell α D β T ^ b ≤ T ^ e := by
  have hB : 0 < α+D+4 := by linarith
  have h := mul_pos hA (Real.rpow_pos_of_pos hB b)
  filter_upwards [eventually_ge_atTop 1,logs hα hD hβ,
    (isLittleO_log_rpow_rpow_atTop b he).bound (inv_pos.mpr h)] with T hT hl hp
  have ht := zero_le_one.trans hT
  have hu := zero_le_one.trans hl.2.1
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hu hl.2.2 hb) hA.le).trans ?_
  rw [Real.mul_rpow hB.le (Real.log_nonneg hT),← mul_assoc]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (Real.log_nonneg hT) b),
    Real.norm_of_nonneg (Real.rpow_nonneg ht _),le_inv_mul_iff₀ h] at hp
  exact hp

lemma start_room {S : Scales} {g : ℝ → ℝ} (hs : S.Physical g) (D : ℝ) :
    ∀ᶠ T : ℝ in atTop, T^D ≤ T^(D+1)*S.W T/2 := by
  have h₀ := zero_lt_one.trans_le hs.t₀_ge
  have hw := power_width_pos hs h₀
  filter_upwards [eventually_ge_atTop S.t₀,eventually_ge_atTop (2/S.W S.t₀)] with T hT ht
  have h := ((div_le_iff₀ hw).mp ht).trans
    (mul_le_mul_of_nonneg_left (power_width_mono hs h₀ hT) (h₀.le.trans hT))
  rw [Real.rpow_add_one (h₀.trans_le hT).ne',mul_assoc]
  linarith only [mul_le_mul_of_nonneg_left h (Real.rpow_nonneg (h₀.le.trans hT) D)]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs
