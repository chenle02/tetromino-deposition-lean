/-
Le Chen. The power separation between the two tolerances. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Diameter.PowerRatios
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal

namespace TetrominoDeposition.Shells.Selected

open Cell (AxisZ)
open Variables (Scales)
open Diameter

namespace Rally

variable {S : Scales} {v : ℝ → ℝ} {T κ : ℝ}

lemma grows (hp : S.Physical v) : ∀ᶠ t : ℝ in atTop, 1 ≤ S.B t := by
  have h₀ := zero_lt_one.trans_le hp.t₀_ge
  have hB := hp.pos _ h₀
  have ht := (tendsto_rpow_atTop hp.a_pos).comp
    (tendsto_id.atTop_div_const h₀)
  filter_upwards [eventually_ge_atTop S.t₀,ht.eventually
    (eventually_ge_atTop (S.R / S.B S.t₀))] with t h ht'
  change S.R / S.B S.t₀ ≤ (t/S.t₀)^S.a at ht'
  have hr := zero_lt_one.trans_le hp.R_ge
  have he := (div_le_div_iff₀ hr hB).mp (hp.ratios S.t₀ t le_rfl h).1
  apply le_of_mul_le_mul_right _ hr
  rw [one_mul]
  exact ((div_le_iff₀ hB).mp ht').trans he

lemma fits_power (hp : S.Physical v) (hT : S.t₀ ≤ T) (hW : S.W S.t₀ ≤ T)
    (hk : 0 < κ) : S.W (T^(1-κ)) ≤ T^(2:ℝ) := by
  have ht := hp.t₀_ge.trans hT
  have ht' := zero_lt_one.trans_le ht
  have he := Real.rpow_le_self_of_one_le ht (by linarith : 1-κ ≤ 1)
  refine (power_width_mono hp (Real.rpow_pos_of_pos ht' _) he).trans ?_
  refine (power_width_linear hp le_rfl hT).trans ?_
  rw [Real.rpow_two,sq]
  exact mul_le_mul (div_le_self ht'.le hp.t₀_ge) hW
    (power_width_pos hp (zero_lt_one.trans_le hp.t₀_ge)).le ht'.le

lemma ratio (hp : S.Physical v) (hT : 1 ≤ T) (hk : 0 < κ)
    (ht : S.t₀ ≤ T^(1-κ)) :
    T^(κ/2*S.a)*S.B (T^(1-κ)) ≤ S.B (T^(1-κ/2))*S.R := by
  have h := Real.rpow_le_rpow_of_exponent_le hT (by linarith : 1-κ ≤ 1-κ/2)
  have h₀ := zero_lt_one.trans_le hT
  have hB := hp.pos _ (zero_lt_one.trans_le (hp.t₀_ge.trans ht))
  have hR := zero_lt_one.trans_le hp.R_ge
  have he := (div_le_div_iff₀ hR hB).mp (hp.ratios _ _ ht h).1
  rwa [← Real.rpow_sub h₀,show 1-κ/2-(1-κ) = κ/2 by ring,
    ← Real.rpow_mul h₀.le] at he

end Rally

end TetrominoDeposition.Shells.Selected
