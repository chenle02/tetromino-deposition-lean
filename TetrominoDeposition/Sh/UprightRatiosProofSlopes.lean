/-
Le Chen. T:sh-order, I10b. P:sh-bar-count II. Book, Chapter 20. Keep the explicit ratio
constant and positivity at both slopes. Adapted from the key estimate of
Shells.Variables.speedRatio.
-/
module

public import TetrominoDeposition.Sh.UprightRatiosProofScales
public import TetrominoDeposition.Shells.Variables.SpeedRatioClosure

@[expose] public section
noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Sh.Upright.Ratios

open Graphical
open Shells Shells.Variables
open Cell (Bits)

theorem slopes {S : Scales} {v : ℝ → ℝ} (h : S.Physical v) : SmallSlopes S v := by
  have ht : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  have hb : 0 < S.b := h.a_pos.trans h.ab
  have hR : 0 < S.R := one_pos.trans_le h.R_ge
  intro x H hx hxH hH
  have hH0 : 0 < H := hx.trans_le hxH
  obtain ⟨r, hr, hBr⟩ := exists_scale h le_rfl
    (show S.B S.t₀ ≤ 1 / H from (le_one_div (h.pos _ ht) hH0).mpr hH)
  obtain ⟨s, hs, hBs⟩ := exists_scale h hr
    (show S.B r ≤ 1 / x from hBr.trans_le (one_div_le_one_div_of_le hx hxH))
  have hr0 := ht.trans_le hr
  have hs0 := hr0.trans_le hs
  have hpr := h.pos r hr0
  have hps := h.pos s hs0
  have eH : H = 1 / S.B r := by rw [hBr, one_div_one_div]
  have ex : x = 1 / S.B s := by rw [hBs, one_div_one_div]
  have hrat := (h.ratios r s hr hs).2.1
  rw [eH, ex, kappa_at h hr0, kappa_at h hs0]
  refine ⟨by positivity, by positivity, ?_⟩
  set q := S.B s / S.B r with hq
  have hq0 : 0 < q := by positivity
  have h1 : q ^ (1 / S.b) ≤ S.R ^ (1 / S.b) * (s / r) := by
    have := Real.rpow_le_rpow hq0.le hrat (by positivity : 0 ≤ 1 / S.b)
    rwa [Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul (by positivity),
      mul_one_div_cancel hb.ne', Real.rpow_one] at this
  have e1 : 1 / S.B s / (1 / S.B r) = q⁻¹ := by rw [hq]; field_simp
  have e2 : S.B s / s / (S.B r / r) = q * (s / r)⁻¹ := by rw [hq]; field_simp
  have hp : 0 < q ^ (1 / S.b) := Real.rpow_pos_of_pos hq0 _
  have h2 : q ^ (1 / S.b) * (r / s) ≤ S.R ^ (1 / S.b) := by
    calc _ ≤ S.R ^ (1 / S.b) * (s / r) * (r / s) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = _ := by field_simp
  rw [e1, e2, Real.inv_rpow hq0.le, Real.rpow_sub hq0, Real.rpow_one, inv_div, inv_div,
    ← mul_div_assoc (S.R ^ (1 / S.b)), le_div_iff₀ hp]
  calc q * (r / s) * q ^ (1 / S.b) = q ^ (1 / S.b) * (r / s) * q := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right h2 hq0.le

end TetrominoDeposition.Sh.Upright.Ratios
