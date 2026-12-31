/- U7 candidate, CM2b. Convergence of the covariance from the joint law.
The moment bounds below are uniform along the given sequence of cuts. -/
module

public import TetrominoDeposition.Goe.CandidateMeanJointTarget
import TetrominoDeposition.Goe.VarianceMoments
import TetrominoDeposition.Gaussian.WalkBounds

@[expose] public section
noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1000000

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe.FlatTransfer

open Endgame

theorem jointToCovariance : JointToCovariance := by
  intro joint α hα D hD T _ μ _ X hm ν _ hw sc lb n hp hn Ω _ P _ K hK hl he
    S _ Q _ B hB m r h L hh hL ht hr hb
  have law := joint α hα D hD T μ X hm ν hw sc lb n hp hn Ω P K hK hl he
    S Q B hB m r h L hh hL ht hr hb
  let a (j : ℕ) := n j ^ (1/3 : ℝ)
  have ha (j : ℕ) : 0 < a j := Real.rpow_pos_of_pos (hp j) _
  have ha3 (j : ℕ) : a j ^ 3 = n j := by
    unfold a
    rw [← Real.rpow_mul_natCast (hp j).le]
    norm_num
  have ha2 (j : ℕ) : a j ^ 2 = n j ^ (2/3 : ℝ) := by
    unfold a
    rw [← Real.rpow_mul_natCast (hp j).le]
    norm_num
  let U (j : ℕ) (w : T × Graphical.Profile ℝ) := X.gain (m j) 0 w / a j
  let V (j : ℕ) (w : T × Graphical.Profile ℝ) := (deltaWalk (r j) w.2 / a j) ^ 2
  let u (w : Ω × S) := forward (step h (K w.1)) (B w.2) 0
  let v (w : Ω × S) := (B w.2 L - B w.2 (-L)) ^ 2
  let R := μ.prod ν
  let R' := P.prod Q
  have uLaw : TendstoInDistribution U atTop u (fun _ => R) R' :=
    law.continuous_comp continuous_fst
  have vLaw : TendstoInDistribution V atTop v (fun _ => R) R' :=
    law.continuous_comp (show Continuous (fun z : ℝ × ℝ => z.2 ^ 2) by fun_prop)
  have uvLaw : TendstoInDistribution (fun j => U j * V j) atTop (u * v) (fun _ => R) R' :=
    law.continuous_comp (show Continuous (fun z : ℝ × ℝ => z.1 * z.2 ^ 2) by fun_prop)
  -- Uniform fourth moment of the normalized gain.
  obtain ⟨C, hC, hbound⟩ := hb
  have mt : Tendsto m atTop atTop := by
    apply (tendsto_natCast_atTop_iff (R := ℝ)).mp
    exact (ht.pos_mul_atTop hh hn).congr fun j => div_mul_cancel₀ _ (hp j).ne'
  obtain ⟨G, hG, hgain⟩ := lb.1 4 (by norm_num)
  let F := C * (h+1) + 1
  have ug : ∀ᶠ j in atTop, Integrable (fun w => U j w ^ 4) R ∧
      (∫ w, U j w ^ 4 ∂R) ≤ G * F ^ 4 := by
    filter_upwards [mt.eventually hgain, mt.eventually sc.choose_spec.2, hbound,
      ht.eventually (gt_mem_nhds (show h < h + 1 by linarith))] with j hj hj' hb' hcut
    have hbj : 0 < X.B (m j) := lt_of_lt_of_le one_pos hj'.1
    obtain ⟨-, hi, hq⟩ := hj (m j) (by simp [two_mul]) 0
    rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num] at hi hq
    simp only [Real.rpow_natCast, Even.pow_abs (by decide : Even 4)] at hi hq
    have hscale : X.B (m j) / a j ≤ F := by
      have h3 : (X.B (m j) / a j) ^ 3 ≤ C * (h+1) := by
        rw [div_pow, ha3, div_le_iff₀ (hp j), mul_assoc]
        exact hb'.trans (mul_le_mul_of_nonneg_left ((div_lt_iff₀ (hp j)).mp hcut).le hC.le)
      by_contra! ho
      have h1 : 1 ≤ X.B (m j) / a j := by unfold F at ho; nlinarith
      have hle := pow_le_pow_right₀ h1 (show 1 ≤ 3 by decide)
      rw [pow_one] at hle
      unfold F at ho
      linarith
    unfold U R
    simp_rw [div_pow]
    refine ⟨hi.div_const _, ?_⟩
    rw [integral_div]
    apply (div_le_div_of_nonneg_right hq (pow_pos (ha j) 4).le).trans
    rw [mul_div_assoc, ← div_pow]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (div_pos hbj (ha j)).le hscale 4) hG.le
  -- The signed increment has an eighth moment on the same height scale.
  let M := ∫ z : ℝ, |z| ^ 8 ∂gaussianReal 0 D
  have hm0 : 0 ≤ M := integral_nonneg fun _ => by positivity
  let J := (2 * (L+1)) ^ 4 * M
  have vg : ∀ᶠ j in atTop, Integrable (fun w => V j w ^ 4) R ∧
      (∫ w, V j w ^ 4 ∂R) ≤ J := by
    filter_upwards [hr.eventually (gt_mem_nhds (show L < L+1 by linarith))] with j hj
    obtain ⟨hi, hq⟩ := Gaussian.walk_segment_moment hw (x := -(r j : ℤ)) (y := r j)
      (d := 2 * r j) (by omega) (by omega) 8
    simp only [Even.pow_abs (by decide : Even 8)] at hi hq
    have hq' : (∫ Y, deltaWalk (r j) Y ^ 8 ∂ν) ≤ Real.sqrt (↑(2*r j : ℕ)) ^ 8 * M := by
      simpa only [deltaWalk, M, Even.pow_abs (by decide : Even 8)] using hq
    unfold V R
    simp_rw [← pow_mul, show 2 * 4 = 8 by decide, div_pow]
    refine ⟨(hi.comp_snd μ).div_const _, ?_⟩
    rw [integral_div, integral_fun_snd (fun Y => deltaWalk (r j) Y ^ 8), probReal_univ, one_smul]
    apply (div_le_div_of_nonneg_right hq' (pow_pos (ha j) 8).le).trans
    rw [mul_div_right_comm, show 8 = 2 * 4 by decide, pow_mul, pow_mul, ← div_pow,
      Real.sq_sqrt (by positivity), ha2]
    push_cast
    apply mul_le_mul_of_nonneg_right _ hm0
    have hn0 := hp j
    apply pow_le_pow_left₀ (by positivity)
    rw [mul_div_assoc]
    exact mul_le_mul_of_nonneg_left hj.le (by norm_num)
  -- A single integrable majorant controls the second moments of each
  -- coordinate and of the product, without any independence assumption.
  have bound (Y : ℕ → T × Graphical.Profile ℝ → ℝ)
      (ym : ∀ j, AEMeasurable (Y j) R)
      (hy : ∀ j w, Y j w ^ 2 ≤ 1 + U j w ^ 4 + V j w ^ 4) :
      ∀ᶠ j in atTop, MemLp (Y j) 2 R ∧ (∫ w, Y j w ^ 2 ∂R) ≤ 1 + G * F ^ 4 + J := by
    filter_upwards [ug, vg] with j hj hk
    have h1 : Integrable (fun w => 1 + U j w ^ 4) R := (integrable_const _).add hj.1
    have h2 : Integrable (fun w => 1 + U j w ^ 4 + V j w ^ 4) R := h1.add hk.1
    have hi : Integrable (fun w => Y j w ^ 2) R := by
      apply h2.mono' ((ym j).pow_const 2).aestronglyMeasurable
      filter_upwards with w
      rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact hy j w
    refine ⟨(memLp_two_iff_integrable_sq (ym j).aestronglyMeasurable).mpr hi,
      (integral_mono hi h2 (hy j)).trans ?_⟩
    rw [integral_add h1 hk.1, integral_add (integrable_const _) hj.1, integral_const,
      probReal_univ, one_smul]
    linarith [hj.2, hk.2]
  have su := bound U uLaw.forall_aemeasurable (fun j w => by
    nlinarith [sq_nonneg (U j w ^ 2 - 1), sq_nonneg (V j w ^ 2)])
  have sv := bound V vLaw.forall_aemeasurable (fun j w => by
    nlinarith [sq_nonneg (V j w ^ 2 - 1), sq_nonneg (U j w ^ 2)])
  have suv := bound (fun j => U j * V j) uvLaw.forall_aemeasurable (fun j w => by
    rw [Pi.mul_apply]
    nlinarith [sq_nonneg (U j w ^ 2 - V j w ^ 2), sq_nonneg (U j w * V j w)])
  obtain ⟨hu, hmu⟩ := VarianceMoments.mean_limit uLaw su
  obtain ⟨hv, hmv⟩ := VarianceMoments.mean_limit vLaw sv
  have hpv := (VarianceMoments.mean_limit uvLaw suv).2
  change Tendsto _ atTop (𝓝 (covariance u v R'))
  rw [covariance_eq_sub hu hv]
  apply (hpv.sub (hmu.mul hmv)).congr'
  filter_upwards [su, sv] with j hj hk
  change (∫ w, (U j * V j) w ∂R) - (∫ w, U j w ∂R) * (∫ w, V j w ∂R) = _
  rw [← covariance_eq_sub hj.1 hk.1]
  unfold U V R LocalData.gainCov
  simp_rw [div_pow]
  rw [covariance_fun_div_left, covariance_fun_div_right, div_div, ← pow_succ, ha3]

end TetrominoDeposition.Goe.FlatTransfer
