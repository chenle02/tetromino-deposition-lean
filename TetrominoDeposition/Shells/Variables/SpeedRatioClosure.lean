/-
Le Chen. Proof of H05a, `SpeedRatio`: the calculation of Chapter 16 with the powers of E:tt-R,
and the growth of K_r(P₀).
-/
module

public import TetrominoDeposition.Shells.Variables.SpeedRatioTarget
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section
noncomputable section

open Filter Set

namespace TetrominoDeposition.Shells.Variables

variable {S : Scales} {v : ℝ → ℝ}

lemma tendsto_of_physical (h : S.Physical v) : Tendsto S.B atTop atTop := by
  have ht : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  have hB := h.pos _ ht
  have hR : 0 < S.R := one_pos.trans_le h.R_ge
  have h1 : Tendsto (fun t : ℝ => S.B S.t₀ / S.R * (t / S.t₀) ^ S.a) atTop atTop :=
    ((tendsto_rpow_atTop h.a_pos).comp (tendsto_id.atTop_div_const ht)).const_mul_atTop
      (by positivity)
  refine tendsto_atTop_mono' _ ?_ h1
  filter_upwards [eventually_ge_atTop S.t₀] with t hts
  have := (h.ratios S.t₀ t le_rfl hts).1
  rw [le_div_iff₀ hB] at this
  calc _ = (t / S.t₀) ^ S.a / S.R * S.B S.t₀ := by ring
    _ ≤ _ := this

lemma exists_scale (h : S.Physical v) {r y : ℝ} (hr : S.t₀ ≤ r) (hy : S.B r ≤ y) :
    ∃ s, r ≤ s ∧ S.B s = y := by
  have ht : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  obtain ⟨T, hT1, hT2⟩ := (((tendsto_of_physical h).eventually_ge_atTop y).and
    (eventually_ge_atTop r)).exists
  obtain ⟨s, hs, he⟩ := intermediate_value_Icc hT2
    (h.continuous.mono fun x hx => mem_Ioi.mpr ((ht.trans_le hr).trans_le hx.1)) ⟨hy, hT1⟩
  exact ⟨s, hs.1, he⟩

lemma sigma_pos (h : S.Physical v) : 0 < S.sigma := by
  have hb : 0 < S.b := h.a_pos.trans h.ab
  have : 2 < 1 / S.b := by rw [lt_div_iff₀ hb]; linarith [h.b_lt]
  unfold Scales.sigma; linarith

lemma kappa_at (h : S.Physical v) {t : ℝ} (ht : 0 < t) : kappa v (1 / S.B t) = S.B t / t := by
  rw [eq_div_iff ht.ne', mul_comm]; exact h.inverse t ht

theorem speedRatio : SpeedRatio := by
  intro S v h
  have ht : 0 < S.t₀ := one_pos.trans_le h.t₀_ge
  have hb : 0 < S.b := h.a_pos.trans h.ab
  have hR : 0 < S.R := one_pos.trans_le h.R_ge
  have hC : 0 < S.R ^ (1 / S.b) := Real.rpow_pos_of_pos hR _
  have key : ∀ x H : ℝ, 0 < x → x ≤ H → H ≤ 1 / S.B S.t₀ →
      0 < kappa v H ∧ kappa v x / kappa v H ≤ S.R ^ (1 / S.b) * (x / H) ^ (1 + S.sigma) := by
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
    refine ⟨by positivity, ?_⟩
    set q := S.B s / S.B r with hq
    have hq0 : 0 < q := by positivity
    have h1 : q ^ (1 / S.b) ≤ S.R ^ (1 / S.b) * (s / r) := by
      have := Real.rpow_le_rpow hq0.le hrat (by positivity : 0 ≤ 1 / S.b)
      rwa [Real.mul_rpow hR.le (by positivity), ← Real.rpow_mul (by positivity),
        mul_one_div_cancel hb.ne', Real.rpow_one] at this
    have e1 : 1 / S.B s / (1 / S.B r) = q⁻¹ := by rw [hq]; field_simp
    have e2 : S.B s / s / (S.B r / r) = q * (s / r)⁻¹ := by rw [hq]; field_simp
    have e3 : 1 + S.sigma = 1 / S.b - 1 := by unfold Scales.sigma; ring
    have hp : 0 < q ^ (1 / S.b) := Real.rpow_pos_of_pos hq0 _
    have h2 : q ^ (1 / S.b) * (r / s) ≤ S.R ^ (1 / S.b) := by
      calc _ ≤ S.R ^ (1 / S.b) * (s / r) * (r / s) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = _ := by field_simp
    rw [e1, e2, e3, Real.inv_rpow hq0.le, Real.rpow_sub hq0, Real.rpow_one, inv_div, inv_div,
      ← mul_div_assoc (S.R ^ (1 / S.b)), le_div_iff₀ hp]
    calc q * (r / s) * q ^ (1 / S.b) = q ^ (1 / S.b) * (r / s) * q := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h2 hq0.le
  refine ⟨sigma_pos h, ⟨_, hC, key⟩, (S.R ^ (1 / S.b))⁻¹, inv_pos.mpr hC, ?_⟩
  intro P₀ hP
  have hP0 : 0 < P₀ := one_pos.trans_le hP
  filter_upwards [(tendsto_of_physical h).eventually_ge_atTop (P₀ * S.B S.t₀),
    eventually_gt_atTop 0] with r hr hr0
  have hBr := h.pos r hr0
  have hB0 := h.pos _ ht
  obtain ⟨hk, hle⟩ := key (1 / S.B r) (P₀ / S.B r) (by positivity)
    (div_le_div_of_nonneg_right hP hBr.le)
    (by rw [div_le_div_iff₀ hBr hB0]; linarith)
  have e : 1 / S.B r / (P₀ / S.B r) = P₀⁻¹ := by field_simp
  have hpw : 0 < P₀ ^ (1 + S.sigma) := Real.rpow_pos_of_pos hP0 _
  rw [kappa_at h hr0, e, Real.inv_rpow hP0.le, div_le_iff₀ hk, ← div_eq_mul_inv,
    div_mul_eq_mul_div, le_div_iff₀ hpw, div_mul_eq_mul_div, div_le_iff₀ hr0] at hle
  rw [inv_mul_le_iff₀ hC, ← mul_div_assoc, le_div_iff₀ hBr]
  linarith

end TetrominoDeposition.Shells.Variables
