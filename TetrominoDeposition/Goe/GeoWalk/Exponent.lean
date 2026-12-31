/- Le Chen. The identity for the reciprocal transform cancels the order-one mean exactly.
Continuous divided differences suffice at both the exponential and logarithm. -/
module

public import TetrominoDeposition.Goe.GeoWalk.Transform
public import Mathlib.Analysis.Calculus.DSlope
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

@[expose] public section
noncomputable section
set_option autoImplicit false
set_option relaxedAutoImplicit false

open MeasureTheory ProbabilityTheory Complex Filter
open scoped Topology

namespace TetrominoDeposition.Goe.Geo.Tilt

def height (n : ℕ) : ℝ := sigma * (n : ℝ) ^ (1/3 : ℝ)
def width (n : ℕ) : ℝ := ell * (n : ℝ) ^ (2/3 : ℝ)

lemma height_top : Tendsto height atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1/3)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop sigma_pos

lemma width_top : Tendsto width atTop atTop :=
  ((tendsto_rpow_atTop (by norm_num : (0:ℝ) < 2/3)).comp
    tendsto_natCast_atTop_atTop).const_mul_atTop ell_pos

lemma width_pos {n : ℕ} (hn : 0 < n) : 0 < width n :=
  mul_pos ell_pos (by positivity)

lemma height_pos {n : ℕ} (hn : 0 < n) : 0 < height n :=
  mul_pos sigma_pos (by positivity)

lemma units (n : ℕ) : height n ^ 2 = 9 * width n := by
  unfold height width ell
  rw [mul_pow, ← Real.rpow_mul_natCast (Nat.cast_nonneg n)]
  norm_num
  ring

lemma tilt_units (p : ℝ) {n : ℕ} (hn : 0 < n) :
    height n * (drift p n - 1) = 9 * p := by
  unfold drift height ell
  have hs := sigma_pos
  rw [add_sub_cancel_left]
  field_simp

def z (t : ℝ) (n : ℕ) : ℂ := cexp ((t / height n : ℝ) * I) - 1

private lemma small (t : ℝ) :
    Tendsto (fun n => ((t / height n : ℝ) : ℂ) * I) atTop (𝓝 0) := by
  simpa using ((tendsto_const_nhds (x := t)).div_atTop height_top).ofReal.mul_const I

lemma scaled_z (t : ℝ) :
    Tendsto (fun n => (height n : ℂ) * z t n) atTop (𝓝 (t * I)) := by
  have hc := (continuousAt_dslope_same.mpr (Complex.hasDerivAt_exp 0).differentiableAt).tendsto
  rw [dslope_same, (Complex.hasDerivAt_exp 0).deriv, Complex.exp_zero] at hc
  have lim := (hc.comp (small t)).const_mul (t * I)
  rw [mul_one] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hz : (height n : ℂ) ≠ 0 := by exact_mod_cast (height_pos hn).ne'
  have h := sub_smul_dslope cexp 0 (((t / height n : ℝ) : ℂ) * I)
  rw [sub_zero, smul_eq_mul, Complex.exp_zero] at h
  unfold z
  rw [← h, Function.comp_apply, ofReal_div]
  field_simp

def delta (p t : ℝ) (n : ℕ) : ℂ :=
  -((drift p n : ℂ)-1)*z t n - m (drift p n) * (1 + (m (-drift p n) : ℂ)) * z t n ^ 2

def exponent (p t : ℝ) : ℂ := p * (t * I) - (t : ℂ)^2

lemma m_cont : Continuous m := by unfold m root; fun_prop

lemma scaled_delta (p t : ℝ) :
    Tendsto (fun n => (width n : ℂ) * delta p t n) atTop (𝓝 (-exponent p t)) := by
  have ha : Tendsto (fun n => (m (drift p n) : ℂ)) atTop (𝓝 3) := by
    have he : (m 1 : ℂ) = 3 := by norm_num [m, root_one]
    rw [← he]; exact ((m_cont.tendsto _).comp (drift_limit p)).ofReal
  have hb : Tendsto (fun n => (m (-drift p n) : ℂ)) atTop (𝓝 2) := by
    have he : (m (-1) : ℂ) = 2 := by norm_num [m, root_neg, root_one]
    rw [← he]; exact ((m_cont.tendsto _).comp (drift_limit p).neg).ofReal
  have hz := scaled_z t
  have lim := (((hz.const_mul (-9*(p:ℂ))).sub
    ((ha.mul (hb.const_add 1)).mul (hz.pow 2)))).div_const 9
  have e : (-9*(p:ℂ)*(t*I) - 3*(1+2)*(t*I)^2) / 9 = -exponent p t := by
    unfold exponent
    rw [mul_pow, I_sq]
    ring
  rw [e] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hu : (height n : ℂ)^2 = 9 * width n := by exact_mod_cast units n
  have ht : (height n : ℂ) * ((drift p n : ℂ) - 1) = 9 * p := by
    exact_mod_cast tilt_units p hn
  have hw : (width n : ℂ) = (height n : ℂ)^2 / 9 := by linear_combination -hu / 9
  rw [hw, neg_mul, ← ht]
  unfold delta
  ring

lemma log_limit (p t : ℝ) :
    Tendsto (fun n => (width n : ℂ) * Complex.log (1 + delta p t n)) atTop
      (𝓝 (-exponent p t)) := by
  have h := scaled_delta p t
  have hd : Tendsto (fun n => 1 + delta p t n) atTop (𝓝 1) := by
    have hh := h.mul (tendsto_inv_atTop_zero.comp width_top).ofReal
    rw [ofReal_zero, mul_zero] at hh
    have h0 : Tendsto (delta p t) atTop (𝓝 0) := by
      refine hh.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hw : (width n : ℂ) ≠ 0 := by exact_mod_cast (width_pos hn).ne'
      rw [Function.comp_apply, ofReal_inv]
      field_simp
    simpa only [add_zero] using h0.const_add 1
  have d := Complex.hasDerivAt_log Complex.one_mem_slitPlane
  have hc := (continuousAt_dslope_same.mpr d.differentiableAt).tendsto
  rw [dslope_same, d.deriv, inv_one] at hc
  have hh := h.mul (hc.comp hd)
  rw [mul_one] at hh
  refine hh.congr fun n => ?_
  have e := sub_smul_dslope Complex.log 1 (1 + delta p t n)
  rw [add_sub_cancel_left, smul_eq_mul, Complex.log_one, sub_zero] at e
  rw [Function.comp_apply, mul_assoc, e]

lemma char_pow_limit (p t u : ℝ) (k : ℕ → ℕ)
    (hk : Tendsto (fun n => (k n : ℝ) / width n) atTop (𝓝 u)) :
    Tendsto (fun n => charFun (centered (drift p n)) (t / height n) ^ k n) atTop
      (𝓝 (cexp (u * exponent p t))) := by
  have lim := Complex.continuous_exp.continuousAt.tendsto.comp
    (hk.ofReal.mul (log_limit p t).neg)
  rw [neg_neg] at lim
  refine lim.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hw : (width n : ℂ) ≠ 0 := by exact_mod_cast (width_pos hn).ne'
  have e : charFun (centered (drift p n)) (t / height n) * (1 + delta p t n) = 1 := by
    have he := char_identity (drift p n) (t / height n)
    unfold delta z
    rw [neg_mul, ← add_sub_assoc, ← sub_eq_add_neg]
    exact he
  have ne := right_ne_zero_of_mul_eq_one e
  have hq : charFun (centered (drift p n)) (t / height n) = (1 + delta p t n)⁻¹ :=
    eq_inv_of_mul_eq_one_left e
  rw [Function.comp_apply, ofReal_div, ofReal_natCast, mul_neg, ← mul_assoc,
    div_mul_cancel₀ _ hw, Complex.exp_neg, Complex.exp_natCast_mul, Complex.exp_log ne, hq, inv_pow]

end TetrominoDeposition.Goe.Geo.Tilt
