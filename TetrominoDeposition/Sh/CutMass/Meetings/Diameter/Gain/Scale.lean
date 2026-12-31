/- Le Chen. IV.1(1). Fix the subdivision using the strict width and square-root ratios. Book,
Chapters 16 and 20. -/
module

public import TetrominoDeposition.Sh.CutMass.Meetings.Diameter.GainTarget
public import TetrominoDeposition.Shells.Variables.UnitRates
public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory Set Filter
open scoped Classical NNReal ENNReal

namespace TetrominoDeposition.Sh.Ramp.Amplify

open Graphical Shells
open Cell (AxisZ)
open Shells.Variables (Scales)
open Shells.Diameter (Region ClockLaw)
open Crossing.Confined
open Refill (cost)

universe u

open Shells.Diameter (power_width_mono power_width_strict)

variable {S : Scales} {g : ℝ → ℝ} {s t A H : ℝ} {n : ℕ}

structure Division (S : Scales) (A H : ℝ) (n : ℕ) : Prop where
  pos : 1 ≤ n
  room : 8 * (A+1) * S.R^2 * ((2*n:ℕ):ℝ)^(2*S.b) ≤ ((2*n:ℕ):ℝ)
  high : H^2 ≤ ((2*n:ℕ):ℝ)

/-- The number of layers depends only on the scales and the requested
radius and gain. Two halves give a whole number of steps on each side. -/
lemma choose_count (hs : S.Physical g) (A H : ℝ) : ∃ n : ℕ, Division S A H n := by
  have hp : 0 < 1 - 2*S.b := by linarith only [hs.b_lt]
  have ht : Tendsto (fun n : ℕ => ((2*n:ℕ):ℝ)) atTop atTop :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).comp (tendsto_atTop_mono
      (f := fun n : ℕ => n) (g := fun n : ℕ => 2*n) (fun n => by omega) tendsto_id)
  obtain ⟨n,hn,hh,hr⟩ := ((eventually_ge_atTop (1:ℕ)).and
    ((ht.eventually (eventually_ge_atTop (H^2))).and
      (ht.eventually ((tendsto_rpow_atTop hp).eventually
        (eventually_ge_atTop (8 * (A+1) * S.R^2)))))).exists
  have hm : 0 < ((2*n:ℕ):ℝ) := by positivity
  refine ⟨n,hn,?_,hh⟩
  refine (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg hm.le (2*S.b))).trans_eq ?_
  rw [← Real.rpow_add hm,sub_add_cancel,Real.rpow_one]

/-- The height saving adds over the short slabs. -/
lemma Division.saving (h : Division S A H n) (hs : S.Physical g)
    (ht : S.t₀ ≤ s) (he : ((2*n:ℕ):ℝ)*s = t) :
    H * S.B t ≤ ((2*n:ℕ):ℝ) * S.B s := by
  let m := ((2*n:ℕ):ℝ)
  have hm : 1 ≤ m := by unfold m; exact_mod_cast (show 1 ≤ 2*n by have := h.pos; omega)
  have hp := zero_lt_one.trans_le (hs.t₀_ge.trans ht)
  have hst := (le_mul_of_one_le_left hp.le hm).trans_eq he
  have hh := (hs.ratios s t ht hst).2.2
  rw [show t/s = m from (div_eq_iff hp.ne').mpr he.symm] at hh
  have ha := (div_le_iff₀ (hs.pos s hp)).mp hh
  have hb : H ≤ Real.sqrt m :=
    (le_abs_self H).trans ((Real.sqrt_sq_eq_abs H) ▸ Real.sqrt_le_sqrt h.high)
  refine (mul_le_mul_of_nonneg_right hb (hs.pos t (hp.trans_le hst)).le).trans
    ((mul_le_mul_of_nonneg_left ha (Real.sqrt_nonneg _)).trans_eq ?_)
  rw [← mul_assoc,Real.mul_self_sqrt (zero_le_one.trans hm)]

/-- Rounding the step down and the real centre to an integer still
leaves room for the full inner interval. -/
lemma Division.width (h : Division S A H n) (hs : S.Physical g) (ha : 0 < A)
    (ht : S.t₀ ≤ s) (he : ((2*n:ℕ):ℝ)*s = t) (hw : 4 ≤ S.W s) :
    ∃ r : ℤ, 0 ≤ r ∧ 2*(r:ℝ) ≤ S.W s ∧ A*S.W t + 1 ≤ (n:ℝ)*r := by
  let r := ⌊S.W s / 2⌋
  have hr : (r:ℝ) ≤ S.W s / 2 := Int.floor_le _
  have hl : S.W s / 2 < (r:ℝ)+1 := Int.lt_floor_add_one _
  have hu : S.W s ≤ 4*r := by linarith only [hw,hl]
  have hr' : 0 ≤ (r:ℝ) := by linarith
  refine ⟨r,by exact_mod_cast hr',by linarith only [hr],?_⟩
  have hm : 1 ≤ ((2*n:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*n by have := h.pos; omega)
  have hp := zero_lt_one.trans_le (hs.t₀_ge.trans ht)
  have hst := (le_mul_of_one_le_left hp.le hm).trans_eq he
  have hw' := power_width_mono hs hp hst
  have hu' := power_width_strict hs ht hm
  rw [he] at hu'
  have h₁ := mul_le_mul_of_nonneg_left hu' (show 0 ≤ 8*(A+1) by positivity)
  have h₂ := mul_le_mul_of_nonneg_right h.room (by linarith only [hw] : 0 ≤ S.W s)
  have h₃ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) n)
  push_cast at h₁ h₂
  linarith only [h₁,h₂,h₃,hw',hw]

end TetrominoDeposition.Sh.Ramp.Amplify
