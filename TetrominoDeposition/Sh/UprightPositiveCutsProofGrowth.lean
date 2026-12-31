/-
Le Chen. T:sh-order, I13 R1. L:sh-i13. Adapted from Sh.PositiveCuts.Growth (SQ2). Book,
Chapter 20.
-/
module

public import TetrominoDeposition.Sh.UprightPositiveCutsTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option relaxedAutoImplicit false
open MeasureTheory Set Filter Function
open scoped NNReal ENNReal Classical Topology

namespace TetrominoDeposition.Sh.Upright.Refill.First
open Graphical Shells Anchor Exchange Cuts
open Shells.Variables (Scales radius)
universe u v

open Asymptotics

lemma grows : Tendsto (fun n : ℝ => Real.log (2+n)) atTop atTop :=
  Real.tendsto_log_atTop.comp (tendsto_atTop_add_const_left _ _ tendsto_id)

lemma gap_cap {b B : ℝ} (hb : 0 < b) (hle : b < B) :
    ∀ᶠ n : ℝ in atTop, 5 * cap b n + 5 ≤ cap B n := by
  filter_upwards [grows.eventually_ge_atTop 1,
    ((tendsto_rpow_atTop (sub_pos.mpr hle)).comp grows).eventually_ge_atTop 10] with n hn hk
  change 10 ≤ Real.log (2+n) ^ (B-b) at hk
  have hp : 0 < Real.log (2+n) := zero_lt_one.trans_le hn
  have hm := Real.one_le_rpow hn hb.le
  unfold cap
  rw [Real.rpow_sub hp,le_div_iff₀ (by positivity)] at hk
  linarith

lemma power_cap (b : ℝ) {a K : ℝ} (ha : 0 < a) (hk : 0 < K) :
    ∀ᶠ n : ℝ in atTop, cap b n ≤ K * n^a := by
  have ht : Tendsto (fun n : ℝ => 2+n) atTop atTop :=
    tendsto_atTop_add_const_left _ _ tendsto_id
  have h := ((isLittleO_log_rpow_rpow_atTop b ha).comp_tendsto ht).bound
    (show 0 < K / 3^a by positivity)
  filter_upwards [h,eventually_ge_atTop 1] with n hn h1
  have hn' : 0 < n := zero_lt_one.trans_le h1
  have hl : 0 ≤ Real.log (2+n) := Real.log_nonneg (by linarith)
  simp only [Function.comp,Real.norm_eq_abs] at hn
  rw [abs_of_nonneg (Real.rpow_nonneg hl _), abs_of_nonneg (by positivity)] at hn
  refine hn.trans ?_
  calc _ ≤ K / 3^a * (3*n)^a := by gcongr; linarith
       _ = K * n^a := by
         rw [Real.mul_rpow (by norm_num) hn'.le,← mul_assoc,div_mul_cancel₀ _ (by positivity)]

lemma cap_budget {b : ℝ} (hb : 0 < b) :
    ∀ᶠ n : ℝ in atTop, 0 ≤ cap b n ∧ 16 * (4 + cap b n)^2 + 2 ≤ n^(1/2 : ℝ) := by
  filter_upwards [grows.eventually_ge_atTop 1,power_cap (b*2) (a := 1/2) (K := 1/402)
    (by norm_num) (by norm_num)] with n hn hk
  have hm := Real.one_le_rpow hn hb.le
  have hp : 0 ≤ Real.log (2+n) := zero_le_one.trans hn
  unfold cap at *
  rw [Real.rpow_mul hp,Real.rpow_two] at hk
  refine ⟨by linarith,?_⟩
  have hl := one_le_pow₀ hm (n := 2)
  nlinarith [sq_le_sq₀ (by linarith : 0 ≤ 4+Real.log (2+n)^b)
    (by linarith : 0 ≤ 5*Real.log (2+n)^b) |>.mpr (by linarith)]

lemma clock_cost {n K C j ε : ℝ} (hn : 0 < n) (hc : 0 < C) :
    K * n^ε * (C*n^(-j))^(1/2 : ℝ) =
      K * C^(1/2 : ℝ) * n^(ε-j/2) := by
  rw [Real.mul_rpow hc.le (by positivity),← Real.rpow_mul hn.le,
    show ε-j/2 = ε+(-j)*(1/2) by ring,Real.rpow_add hn]
  ring

end TetrominoDeposition.Sh.Upright.Refill.First
