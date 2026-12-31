/- Le Chen. V.2. Absorb the motion error into the small cone and the cost budget. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Costs.Logs
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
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

variable {S : Scales} {g : ℝ → ℝ} {F : Shells.Variables.Shape} {B₀ α D β ε C p K : ℝ}

/-- Strictly sublinear width leaves room for every fixed logarithmic power. -/
lemma in_cone (hs : S.Physical g) (hf : F.Valid S g B₀)
    (hα : 0 < α) (hD : 1 ≤ D) (hβ : 0 < β) (hC : 0 < C) (hp : 0 ≤ p) :
    ∀ᶠ T : ℝ in atTop, ∀ h : ℝ, T^β ≤ h → C * S.W h * ell α D β T ^ p ≤ F.q * h := by
  have ht := zero_lt_one.trans_le hs.t₀_ge
  have hW := power_width_pos hs ht
  have hR := zero_lt_one.trans_le hs.R_ge
  have hq := hf.q_pos
  let A := S.R^2 * S.W S.t₀
  have hA : 0 < A := by unfold A; positivity
  have he := mul_pos hβ (show 0 < 1-2*S.b by linarith [hs.b_lt])
  filter_upwards [eventually_ge_atTop 1,(tendsto_rpow_atTop hβ).eventually
    (eventually_ge_atTop S.t₀),logs hα hD hβ,
    absorb hα hD hβ (div_pos (mul_pos hC hA) hq) hp he] with T hT ht' hl h
  intro t hst
  let s := T^β
  let l := ell α D β T
  have hs₀ : 0 < s := ht.trans_le ht'
  have hl₀ : 0 < l := zero_lt_one.trans_le hl.2.1
  have h₁ : S.W s ≤ A * s^(2*S.b) := by
    have hh := power_width_strict hs le_rfl (m := s) (hs.t₀_ge.trans ht')
    have hle := power_width_mono hs hs₀ (le_mul_of_one_le_right hs₀.le hs.t₀_ge)
    exact (hle.trans hh).trans_eq (by unfold A; ring)
  have h₂ : C * A * l^p ≤ F.q * s^(1-2*S.b) := by
    rw [div_mul_eq_mul_div,div_le_iff₀' hq,Real.rpow_mul (zero_le_one.trans hT)] at h
    exact h
  have h₃ : 0 ≤ t/s := div_nonneg (hs₀.le.trans hst) hs₀.le
  calc
    C * S.W t * l^p ≤ C * (t/s * (A * s^(2*S.b))) * l^p := by
      have hw := (power_width_linear hs ht' hst).trans (mul_le_mul_of_nonneg_left h₁ h₃)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC.le) (by positivity)
    _ = t/s * (C * A * l^p * s^(2*S.b)) := by ring
    _ ≤ t/s * (F.q * s^(1-2*S.b) * s^(2*S.b)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h₂ (by positivity)) h₃
    _ = F.q * t := by
      rw [mul_assoc F.q,← Real.rpow_add hs₀,sub_add_cancel,Real.rpow_one,
        mul_left_comm,div_mul_cancel₀ _ hs₀.ne']

lemma budget (hf : F.Valid S g B₀) (hα : 0 < α) (hD : 1 ≤ D) (hβ : 0 < β)
    (hC : 0 < C) (hp : 0 ≤ p) (hK : 0 < K) (k : ℕ) (he : 0 < ε) :
    ∀ᶠ T : ℝ in atTop, (1+1/8)*F.C*(1+C*ell α D β T^p)^F.m +
      K*ell α D β T^k + 1 ≤ T^ε := by
  have hF := zero_lt_one.trans_le hf.C_ge
  let A := (1+1/8)*F.C
  have hA : 0 < A := by unfold A; positivity
  filter_upwards [logs hα hD hβ,
    absorb hα hD hβ (show 0 < 3*A*(1+C)^F.m by positivity)
      (show 0 ≤ p * (F.m:ℝ) by positivity) he,
    absorb hα hD hβ (show 0 < 3*K by positivity) (Nat.cast_nonneg k) he,
    (tendsto_rpow_atTop he).eventually (eventually_ge_atTop 3)] with T hl h₁ h₂ h₃
  let l := ell α D β T
  have hl' : 1 ≤ l := hl.2.1
  have h₄ : 1+C*l^p ≤ (1+C)*l^p := by
    rw [add_mul,one_mul]
    exact add_le_add_left (Real.one_le_rpow hl' hp) _
  have h₅ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg zero_le_one (mul_nonneg hC.le (Real.rpow_nonneg (zero_le_one.trans hl') _)))
    h₄ F.m) hA.le
  rw [mul_pow] at h₅
  rw [Real.rpow_mul_natCast (zero_le_one.trans hl')] at h₁
  rw [Real.rpow_natCast] at h₂
  change A*(1+C*l^p)^F.m + K*l^k + 1 ≤ T^ε
  change 3*A*(1+C)^F.m*(l^p)^F.m ≤ T^ε at h₁
  change 3*K*l^k ≤ T^ε at h₂
  linarith only [h₁,h₂,h₃,h₅]

end TetrominoDeposition.Sh.Cuts.Parts.Supply.Meetings.Costs
