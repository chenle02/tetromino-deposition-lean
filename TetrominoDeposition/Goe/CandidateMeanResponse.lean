/- U7 candidate, CM3. Transfer the dyadic response to short positive
durations of the limiting field, using the same convergent sequence. -/
module

public import TetrominoDeposition.Goe.CandidateMeanTarget
import TetrominoDeposition.Gaussian.WalkClosure

@[expose] public section
noncomputable section

set_option autoImplicit false

open MeasureTheory Filter
open scoped NNReal Topology

namespace TetrominoDeposition.Goe.FlatTransfer

theorem dyadicResponse : DyadicResponse := by
  intro est conv α hα v D Λ hv hs hR hD hΛ T _ μ _ N A hm n hp hn h hh hd
    Ω _ P _ K hK hlat he S _ Q _ B hw
  obtain ⟨ν, hν, hwalk⟩ := Gaussian.walkExists D hD
  obtain ⟨b, sc, localB, C, hC, hb⟩ := est α hα v D Λ hv hs hR hD hΛ T μ N A hm ν hwalk
  let X : Endgame.LocalData T := ⟨N, A, v 0, b⟩
  have lim := (hR T μ N A hm ν hwalk).2
  have hpos : 0 < h := lt_of_lt_of_le one_pos hh.1
  let time (k : ℕ) := h / (2 : ℝ) ^ k
  have htime : Tendsto time atTop (𝓝 0) :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)).const_div_atTop h
  -- Choose the relative width tolerance before either limit.
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  let d := min 1 (ε / (2 * C))
  have hd0 : 0 < d := by unfold d; positivity
  have hde : C * d < ε := by
    have ha := (le_div_iff₀ (show 0 < 2*C by positivity)).mp
      (show d ≤ ε / (2*C) from min_le_right _ _)
    linarith
  have hz : Tendsto (fun k => C ^ 2 * Real.sqrt (time k)) atTop (𝓝 0) := by
    simpa using htime.sqrt.const_mul (C ^ 2)
  filter_upwards [hz.eventually (gt_mem_nhds (pow_pos hd0 3))] with k hk
  let t := time k
  let L := Real.sqrt t
  have ht : 0 < t := by unfold t time; positivity
  have hl : 0 < L := Real.sqrt_pos.2 ht
  have hsmall : C ^ 2 * t ^ 2 < d ^ 3 * L ^ 3 := by
    have hsq : L ^ 2 = t := Real.sq_sqrt ht.le
    change C ^ 2 * L < d ^ 3 at hk
    rw [← hsq]
    convert mul_lt_mul_of_pos_right hk (pow_pos hl 3) using 1
    ring
  -- For this fixed k, the physical age eventually has nonnegative
  -- dyadic exponent and the duration is exactly dyadicTime(n)/2^k.
  let a (j : ℕ) := (⌈Real.logb 2 (n j)⌉ - (k : ℤ)).toNat
  let m (j : ℕ) := (2 : ℕ) ^ a j
  have hlog := (Real.tendsto_logb_atTop (by norm_num : (1:ℝ) < 2)).comp hn
  have ha : Tendsto a atTop atTop := by
    refine tendsto_atTop.2 fun l => ?_
    filter_upwards [hlog.eventually (eventually_ge_atTop ((l : ℝ) + k))] with j hj
    have e : (l : ℤ) + k ≤ ⌈Real.logb 2 (n j)⌉ := by
      exact_mod_cast hj.trans (Int.le_ceil _)
    unfold a
    omega
  have hage : Tendsto (fun j => (m j : ℝ) / n j) atTop (𝓝 t) := by
    apply (hd.div_const ((2 : ℝ) ^ k)).congr'
    filter_upwards [hlog.eventually (eventually_ge_atTop (k : ℝ))] with j hj
    have e : (k : ℤ) ≤ ⌈Real.logb 2 (n j)⌉ := by
      exact_mod_cast hj.trans (Int.le_ceil _)
    have eq : (a j : ℤ) = ⌈Real.logb 2 (n j)⌉ - k :=
      Int.toNat_of_nonneg (sub_nonneg.mpr e)
    unfold m dyadicTime
    push_cast
    rw [← zpow_natCast (2 : ℝ) (a j), eq, zpow_sub₀ (by norm_num : (2:ℝ) ≠ 0),
      zpow_natCast, div_right_comm]
  -- Rounding up the radius preserves its scaled limit.
  let w (j : ℕ) := n j ^ (2/3 : ℝ)
  let r (j : ℕ) := ⌈L * w j⌉₊
  have hwpos (j : ℕ) : 0 < w j := Real.rpow_pos_of_pos (hp j) _
  have hwin : Tendsto w atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp hn
  have hrad : Tendsto (fun j => (r j : ℝ) / w j) atTop (𝓝 L) := by
    have hr := (tendsto_nat_ceil_div_atTop.comp (hwin.const_mul_atTop hl)).mul_const L
    rw [one_mul] at hr
    apply hr.congr
    intro j
    change (r j : ℝ) / (L * w j) * L = _
    have := hwpos j
    field_simp
  have hbound : ∀ᶠ j in atTop, X.B (m j) ^ 3 ≤ C * (m j : ℝ) := by
    filter_upwards [ha.eventually hb] with j hj
    simpa [m, X] using hj.1
  have hc := conv α hα D hD T μ X hm ν hwalk sc localB n hp hn Ω P K hK hlat he
    S Q B hw m r t L ht hl hage hrad ⟨C, hC, hbound⟩
  have hcov : Tendsto (fun j => X.gainCov μ ν (m j) (r j) / (m j : ℝ)) atTop
      (𝓝 (currentCov P K Q B t L / t)) := by
    apply (hc.div hage ht.ne').congr
    intro j
    exact div_div_div_cancel_right₀ (hp j).ne' _ _
  have hresp : Tendsto (fun j => (D : ℝ) ^ 2 * slopeResponse μ N A ν (m j) / (m j : ℝ))
      atTop (𝓝 ((D : ℝ) ^ 2 * Λ)) := by
    simpa [Function.comp_def, m, mul_div_assoc] using (lim.comp ha).const_mul ((D : ℝ) ^ 2)
  rw [Real.dist_eq, abs_sub_comm]
  refine lt_of_le_of_lt (le_of_tendsto (hresp.sub hcov).abs ?_) hde
  -- Compare cubes in scaled variables. All thresholds in this step can
  -- depend on k, whereas the bound C and tolerance d are fixed.
  have hlt := Tendsto.eventually_lt ((hage.pow 2).const_mul (C ^ 2))
    ((hrad.pow 3).const_mul (d ^ 3)) hsmall
  have hmTop : Tendsto m atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℕ) < 2)).comp ha
  filter_upwards [hlt, ha.eventually hb, hbound, hmTop.eventually sc.choose_spec.2]
    with j hj he' hbj hsc
  have wr : w j ^ 3 = n j ^ 2 := by
    unfold w
    rw [← Real.rpow_mul_natCast (hp j).le]
    norm_num
  rw [div_pow, div_pow, wr, ← mul_div_assoc, ← mul_div_assoc,
    div_lt_div_iff_of_pos_right (pow_pos (hp j) 2)] at hj
  have hmj : 0 < (m j : ℝ) := by unfold m; positivity
  have hrj : 0 < (r j : ℝ) := lt_of_lt_of_le (mul_pos hl (hwpos j)) (Nat.le_ceil _)
  have hwidth : X.width (m j) ≤ d * (r j : ℝ) := by
    by_contra! hgt
    have hcub := pow_le_pow_left₀ (mul_pos hd0 hrj).le hgt.le 3
    have hupper : X.width (m j) ^ 3 ≤ (C * (m j : ℝ)) ^ 2 := by
      have hposB : 0 ≤ X.B (m j) := le_trans zero_le_one hsc.1
      rw [Endgame.LocalData.width, ← pow_mul, show 2*3 = 3*2 by decide, pow_mul]
      exact pow_le_pow_left₀ (pow_nonneg hposB _) hbj _
    rw [mul_pow] at hupper hcub
    exact hj.not_ge (hcub.trans hupper)
  have hwle : X.width (m j) ≤ r j :=
    hwidth.trans (mul_le_of_le_one_left hrj.le (min_le_left _ _))
  have herr := he'.2 (r j) hwle
  rw [← sub_div, abs_div, abs_of_pos hmj, div_le_iff₀ hmj]
  refine herr.trans ?_
  calc
    _ ≤ C * (2 : ℝ) ^ a j * d := mul_le_mul_of_nonneg_left
      ((div_le_iff₀ hrj).mpr hwidth) (by positivity)
    _ = C * d * (m j : ℝ) := by unfold m; push_cast; ring

end TetrominoDeposition.Goe.FlatTransfer
