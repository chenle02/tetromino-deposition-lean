/- U7 candidate, CM1. Compare the uncentred physical response with the
covariance uniformly over all sufficiently large radii at dyadic ages. -/
module

public import TetrominoDeposition.Goe.CandidateMeanTarget
import TetrominoDeposition.Goe.ConstantsLaw
import TetrominoDeposition.Goe.ConstantsSpeed
import TetrominoDeposition.Endgame.MainTheorems

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe.FlatTransfer

open Cell Endgame

theorem dyadicEstimates : DyadicEstimates := by
  intro α hα v D Λ hv _ hR hD hΛ T _ μ _ N A hm ν _ hw
  -- Retain the scale and directions from the physical line construction.
  have h5 := savingBand.{0} Edge.edgeChord α hα
  obtain ⟨ps, lc⟩ := slopes_cover α hα h5
  obtain ⟨pc, lr, ip⟩ := contacts_prices α hα ps lc
  have fm := flat_moments α hα pc (site_recovery α hα ps lc) lr lc
  obtain ⟨u, B, _, _, _, cv, sp, -, -, -, -, -, ft, -, -, dir⟩ :=
    common_scale α hα fm ip (zeroSlopeSaving Edge.edgeChord α hα)
  have eu := physicalSpeed_unique (physicalSpeed_of hα cv) hv
  subst u
  let X := lineData v B N A
  obtain ⟨vel, sc, -, -, -, lb⟩ := localSupply α hα v B cv sp ft T μ N A hm
  have loc := lb D ν hw
  have hc := curvatureSupply α hα ν D hD hw T μ X B hm vel sc (fun _ => rfl) dir loc
  obtain ⟨c, _, hc0, -, hlow⟩ := hc.2.1
  obtain ⟨F, hF, hcov⟩ := hc.2.2 1 one_pos
  -- The response limit and the lower bound on curvature give a common
  -- upper bound on B³/m along powers of two, before choosing the radius.
  have lim := (hR T μ N A hm ν hw).2
  let G := (Λ + 1) / c
  have hg : 0 < G := by unfold G; positivity
  have ht : Tendsto (fun j : ℕ => (2 : ℕ) ^ j) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  refine ⟨X.B, sc, loc, max G (F * G), lt_of_lt_of_le hg (le_max_left _ _), ?_⟩
  filter_upwards [ht.eventually hlow, ht.eventually hcov,
    lim.eventually (gt_mem_nhds (show Λ < Λ + 1 by linarith))] with j hlo hrad hup
  have eq : slopeResponse μ N A ν (2 ^ j) = X.response μ ν (2 ^ j) :=
    (response_book hc _).2.2
  rw [eq] at hup
  have hp : 0 < (2 : ℝ) ^ j := by positivity
  have hb : X.B (2 ^ j) ^ 3 ≤ G * (2 : ℝ) ^ j := by
    have h := hlo.1.trans (le_of_lt ((div_lt_iff₀ hp).mp hup))
    unfold G
    rw [div_mul_eq_mul_div, le_div_iff₀ hc0, mul_comm _ c]
    exact h
  refine ⟨hb.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hp.le), ?_⟩
  intro r hr
  have h := hrad r hr
  rw [Real.rpow_neg_one, inv_div] at h
  rw [eq]
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (div_nonneg (sq_nonneg _) (Nat.cast_nonneg r)))
  calc
    F * X.B (2 ^ j) ^ 3 ≤ F * (G * (2 : ℝ) ^ j) := mul_le_mul_of_nonneg_left hb hF.le
    _ = F * G * (2 : ℝ) ^ j := (mul_assoc _ _ _).symm
    _ ≤ max G (F * G) * (2 : ℝ) ^ j := mul_le_mul_of_nonneg_right (le_max_right _ _) hp.le

end TetrominoDeposition.Goe.FlatTransfer
