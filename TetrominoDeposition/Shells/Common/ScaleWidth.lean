/-
Le Chen. Choosing an exact panel width at large scales. Book, Chapter 16.
-/
module

public import TetrominoDeposition.Shells.Common.Target
public import TetrominoDeposition.Shells.Interior.SepWidth
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Function Set Filter
open scoped NNReal ENNReal Topology

namespace TetrominoDeposition.Shells.Common

open Cell (AxisZ)
open Variables (Scales Shape)

open Diameter (power_width_linear power_width_pos)

variable {S : Scales} {v : ℝ → ℝ}

private lemma scale_identity (h : S.Physical v) {r s D : ℝ} (hr : 0 < r) (hs : 0 < s)
    (hd : 0 < D) {k : ℕ} (he : S.W r = D*k*S.W s) :
    (k:ℝ)*S.B s = Real.sqrt ((k:ℝ)/D) * S.B r := by
  have hb := h.pos _ hs
  have hb' := h.pos _ hr
  refine (sq_eq_sq₀ (by positivity) (by positivity)).mp ?_
  change S.B r ^ 2 = D*k*S.B s ^ 2 at he
  rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),he]
  rw [← mul_assoc ((k:ℝ)/D) (D*k) _,← mul_assoc ((k:ℝ)/D) D _,
    div_mul_cancel₀ _ hd.ne',sq (k:ℝ)]

lemma choose_width (h : S.Physical v) {D : ℝ} (hd : 2 ≤ D) {k : ℕ} (hk : 1 ≤ k)
    (T : ℝ) : ∀ᶠ r : ℝ in atTop, ∃ s : ℝ, T ≤ s ∧ 0 < s ∧ (k:ℝ)*s ≤ r/2 ∧
      S.W r = D*k*S.W s ∧ (k:ℝ)*S.B s = Real.sqrt ((k:ℝ)/D) * S.B r := by
  let t := max T S.t₀
  have ht : S.t₀ ≤ t := le_max_right _ _
  have ht₀ := zero_lt_one.trans_le (h.t₀_ge.trans ht)
  have hw := power_width_pos h ht₀
  have hd₀ : 0 < D := by linarith
  have hk₁ : (1:ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hk₀ := zero_lt_one.trans_le hk₁
  have hd' : 1 ≤ D*k := one_le_mul_of_one_le_of_one_le (by linarith) hk₁
  have hp : 0 < D*k*S.W t := by positivity
  filter_upwards [eventually_ge_atTop t,Interior.sep_width h (inv_pos.mpr hp)] with r hr hl
  have hr₀ := ht₀.trans_le hr
  have hl' : D*k*S.W t ≤ S.W r := by
    rwa [← div_eq_inv_mul,one_le_div hp] at hl
  have hc₀ : ContinuousOn S.B (Icc t r) := h.continuous.mono fun _ hs => ht₀.trans_le hs.1
  have hc : ContinuousOn (fun s => D*k*S.W s) (Icc t r) := continuousOn_const.mul (hc₀.pow 2)
  have hu : S.W r ≤ D*k*S.W r :=
    le_mul_of_one_le_left (power_width_pos h hr₀).le hd'
  obtain ⟨s,⟨hs,hs'⟩,he⟩ := intermediate_value_Icc hr hc (show S.W r ∈
    Icc (D*k*S.W t) (D*k*S.W r) from ⟨hl',hu⟩)
  have hs₀ := ht₀.trans_le hs
  have he' : S.W r = D*k*S.W s := he.symm
  refine ⟨s,(le_max_left _ _).trans hs,hs₀,?_,he',scale_identity h hr₀ hs₀ hd₀ he'⟩
  have hh := power_width_linear h (ht.trans hs) hs'
  rw [he'] at hh
  have hle := (le_div_iff₀ hs₀).mp (le_of_mul_le_mul_right hh (power_width_pos h hs₀))
  linarith only [hle,mul_le_mul_of_nonneg_right hd (mul_pos hk₀ hs₀).le]

end TetrominoDeposition.Shells.Common
